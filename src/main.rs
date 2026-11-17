//! The `pqcert` command-line tool.

use std::error::Error;
use std::fmt::Write as _;
use std::fs::{File, OpenOptions};
use std::io::{self, Read as _, Write as _};
use std::net::IpAddr;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use clap::builder::styling::{AnsiColor, Effects, Style, Styles};
use clap::{Args, Parser, Subcommand};
use serde_json::{Map, Value};
use sha2::{Digest as _, Sha384};

use pqcert::der::asn1::ObjectIdentifier;
use pqcert::der::oid::db::rfc5280;
use pqcert::der::{DateTime, Decode as _};
use pqcert::x509_cert::name::Name;
use pqcert::x509_cert::request::CertReq;
use pqcert::x509_cert::spki::SubjectPublicKeyInfoOwned;
use pqcert::{
    Algorithm, AltName, Block, Certificate, Extensions, PrivateKey, PublicKey, Request, Subject,
    Template, Usage, Zeroizing, oid_name, x509_cert,
};

type CliResult<T = ()> = Result<T, Box<dyn Error>>;

/// Enough for a bundle of about a hundred ML-DSA-87 certificates.
const MAX_INPUT_LEN: usize = 1 << 20;
const STDIN: &str = "-";

const PURPOSES: [(&str, ObjectIdentifier); 6] = [
    ("server-auth", rfc5280::ID_KP_SERVER_AUTH),
    ("client-auth", rfc5280::ID_KP_CLIENT_AUTH),
    ("code-signing", rfc5280::ID_KP_CODE_SIGNING),
    ("email-protection", rfc5280::ID_KP_EMAIL_PROTECTION),
    ("time-stamping", rfc5280::ID_KP_TIME_STAMPING),
    ("ocsp-signing", rfc5280::ID_KP_OCSP_SIGNING),
];

const STYLES: Styles = Styles::styled()
    .header(AnsiColor::Yellow.on_default().effects(Effects::BOLD))
    .literal(AnsiColor::Green.on_default())
    .placeholder(AnsiColor::Cyan.on_default())
    .usage(AnsiColor::Yellow.on_default().effects(Effects::BOLD))
    .valid(AnsiColor::Green.on_default());
const BOLD: Style = Style::new().bold();
const GOOD: Style = AnsiColor::Green.on_default().bold();

#[derive(Parser)]
#[command(
    name = "pqcert",
    version,
    about = "CNSA 2.0 X.509 certificates (ML-DSA-87 and ML-KEM-1024)",
    after_help = "Inputs may be PEM or DER. Use \"-\" for stdin. Output is PEM on stdout.",
    styles = STYLES
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Generate a private key.
    GenerateKey {
        /// ml-dsa-87 or ml-kem-1024.
        #[arg(short, long, default_value_t = Algorithm::MlDsa87)]
        algorithm: Algorithm,

        /// Write to a new file that only its owner can read, instead of stdout.
        #[arg(short, long)]
        out: Option<PathBuf>,
    },

    /// Get the public key from a private key.
    GetPublicKey {
        /// Private key file.
        keyfile: String,
    },

    /// Create a self-signed certificate.
    SelfSign {
        /// Private key file.
        keyfile: String,

        /// Validity duration in s, m, h, d or y (e.g. "90d", "10y").
        #[arg(value_parser = parse_duration)]
        duration: NonZeroU64,

        #[command(flatten)]
        subject: SubjectArgs,

        #[command(flatten)]
        usage: UsageArgs,
    },

    /// Create a certificate signing request.
    Request {
        /// Private key file.
        keyfile: String,

        #[command(flatten)]
        subject: SubjectArgs,

        #[command(flatten)]
        usage: UsageArgs,
    },

    /// Issue a certificate for a request or an ML-KEM public key.
    ///
    /// The subject comes from the request unless any subject option is given.
    /// The usage always comes from --ca or --eku, never from the request.
    Sign {
        /// CA private key file.
        ca_keyfile: String,

        /// CA certificate file.
        ca_certfile: String,

        /// Validity duration in s, m, h, d or y (e.g. "90d", "10y").
        #[arg(value_parser = parse_duration)]
        duration: NonZeroU64,

        /// Certificate request, or an ML-KEM-1024 public key (which cannot sign a request).
        #[arg(default_value = STDIN)]
        request: String,

        #[command(flatten)]
        subject: SubjectArgs,

        #[command(flatten)]
        usage: UsageArgs,
    },

    /// Verify a certificate chain against trusted self-signed certificates.
    Verify {
        /// File with one or more trusted self-signed certificates.
        trusted: String,

        /// The certificate to verify, followed by any intermediate CAs in order.
        #[arg(default_value = STDIN)]
        chain: String,

        /// Verify at this UTC time (e.g. "2030-01-01T00:00:00Z") instead of now.
        #[arg(long, value_parser = parse_time)]
        at: Option<DateTime>,

        /// Output as JSON.
        #[arg(long)]
        json: bool,
    },

    /// Show certificates, requests or public keys without trusting them.
    Inspect {
        /// File to inspect.
        #[arg(default_value = STDIN)]
        file: String,

        /// Output as JSON.
        #[arg(long)]
        json: bool,
    },
}

#[derive(Args)]
struct SubjectArgs {
    /// Distinguished name (e.g. "CN=example.com,O=Example,C=US").
    #[arg(long, value_parser = pqcert::parse_name)]
    subject: Option<Name>,

    /// DNS alternative name (repeatable).
    #[arg(long)]
    dns: Vec<String>,

    /// IP address alternative name (repeatable).
    #[arg(long)]
    ip: Vec<IpAddr>,

    /// Email alternative name (repeatable).
    #[arg(long)]
    email: Vec<String>,

    /// URI alternative name (repeatable).
    #[arg(long)]
    uri: Vec<String>,
}

impl SubjectArgs {
    /// `None` if no subject option was given.
    fn into_subject(self) -> Option<Subject> {
        let alt_names: Vec<_> = (self.dns.into_iter().map(AltName::Dns))
            .chain(self.ip.into_iter().map(AltName::Ip))
            .chain(self.email.into_iter().map(AltName::Email))
            .chain(self.uri.into_iter().map(AltName::Uri))
            .collect();
        if self.subject.is_none() && alt_names.is_empty() {
            return None;
        }
        let name = self.subject.unwrap_or_default();
        Some(Subject { name, alt_names })
    }
}

#[derive(Args)]
struct UsageArgs {
    /// The subject is a certification authority.
    #[arg(long, conflicts_with = "eku")]
    ca: bool,

    /// Maximum number of intermediate CAs below this CA.
    #[arg(long, requires = "ca")]
    path_len: Option<u8>,

    /// Extended key usage (repeatable): server-auth, client-auth, code-signing,
    /// email-protection, time-stamping, ocsp-signing, or a dotted OID.
    #[arg(long, value_parser = parse_purpose)]
    eku: Vec<ObjectIdentifier>,
}

impl UsageArgs {
    fn into_usage(self) -> Usage {
        if self.ca {
            Usage::Ca {
                path_len: self.path_len,
            }
        } else {
            Usage::EndEntity { purposes: self.eku }
        }
    }
}

fn parse_purpose(text: &str) -> Result<ObjectIdentifier, String> {
    match PURPOSES.iter().find(|(name, _)| *name == text) {
        Some(&(_, oid)) => Ok(oid),
        None => text.parse().map_err(|_| {
            let names = PURPOSES.map(|(name, _)| name).join(", ");
            format!("expected a dotted OID or one of: {names}")
        }),
    }
}

/// Parse a duration such as "90d" into seconds. A year is 365 days.
fn parse_duration(text: &str) -> Result<NonZeroU64, &'static str> {
    const UNITS: [(char, u64); 5] = [
        ('s', 1),
        ('m', 60),
        ('h', 3600),
        ('d', 86_400),
        ('y', 365 * 86_400),
    ];
    UNITS
        .iter()
        .find_map(|&(unit, seconds)| {
            let count: u64 = text.strip_suffix(unit)?.parse().ok()?;
            NonZeroU64::new(count.checked_mul(seconds)?)
        })
        .ok_or("expected a positive number followed by s, m, h, d or y")
}

fn parse_time(text: &str) -> Result<DateTime, &'static str> {
    text.parse()
        .map_err(|_| "expected a time such as 2030-01-01T00:00:00Z")
}

fn main() {
    if let Err(e) = run(Cli::parse().command) {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

fn run(command: Command) -> CliResult {
    match command {
        Command::GenerateKey { algorithm, out } => {
            let pem = PrivateKey::generate(algorithm)?.to_pem()?;
            match out {
                Some(path) => write_secret_file(&path, pem.as_bytes()),
                None => write_stdout(&pem),
            }
        }
        Command::GetPublicKey { keyfile } => {
            write_stdout(&load(&keyfile, PrivateKey::parse)?.public_key().to_pem()?)
        }
        Command::SelfSign {
            keyfile,
            duration,
            subject,
            usage,
        } => {
            let subject = subject.into_subject().filter(|s| !s.name.is_empty());
            let template = template(subject.ok_or("--subject is required")?, usage, duration)?;
            let key = load(&keyfile, PrivateKey::parse)?;
            write_stdout(&pqcert::self_sign(&key, &template)?.to_pem()?)
        }
        Command::Request {
            keyfile,
            subject,
            usage,
        } => {
            let subject = subject.into_subject().ok_or(SUBJECT_REQUIRED)?;
            let key = load(&keyfile, PrivateKey::parse)?;
            write_stdout(&Request::new(&key, &subject, &usage.into_usage())?.to_pem()?)
        }
        Command::Sign {
            ca_keyfile,
            ca_certfile,
            duration,
            request,
            subject,
            usage,
        } => {
            at_most_one_stdin(&[&ca_keyfile, &ca_certfile, &request])?;
            let ca_key = load(&ca_keyfile, PrivateKey::parse)?;
            let ca_cert = load(&ca_certfile, Certificate::parse)?;
            let (public_key, request) = load_request(&request)?;
            let subject = match (subject.into_subject(), request) {
                (Some(subject), _) => subject,
                (None, Some(request)) => request.subject()?,
                (None, None) => return Err(SUBJECT_REQUIRED.into()),
            };
            let template = template(subject, usage, duration)?;
            write_stdout(&pqcert::issue(&ca_key, &ca_cert, &public_key, &template)?.to_pem()?)
        }
        Command::Verify {
            trusted,
            chain,
            at,
            json,
        } => {
            let now = at.map_or_else(unix_time, |at| Ok(at.unix_duration().as_secs()))?;
            cmd_verify(&trusted, &chain, now, json)
        }
        Command::Inspect { file, json } => {
            let blocks = load(&file, pqcert::decode_blocks)?;
            let reports = blocks.iter().map(describe).collect::<CliResult<Vec<_>>>()?;
            write_stdout(&render(&reports, json)?)
        }
    }
}

const SUBJECT_REQUIRED: &str =
    "a subject is required: use --subject, --dns, --ip, --email or --uri";

fn template(subject: Subject, usage: UsageArgs, seconds: NonZeroU64) -> CliResult<Template> {
    if !usage.ca && usage.eku.is_empty() {
        return Err("a usage is required: use --ca or --eku".into());
    }
    let not_before = unix_time()?;
    Ok(Template {
        subject,
        usage: usage.into_usage(),
        not_before,
        // notAfter is inclusive, so the period ends a second before now + duration.
        not_after: not_before.saturating_add(seconds.get().saturating_sub(1)),
    })
}

/// The key to certify and the request it came from, if any.
fn load_request(path: &str) -> CliResult<(PublicKey, Option<Request>)> {
    let input = read_input(path)?;
    let in_file = |e| format!("{path}: {e}");
    let blocks = pqcert::decode_blocks(&input).map_err(in_file)?;
    let is_public_key = |block: &Block| SubjectPublicKeyInfoOwned::from_der(&block.der).is_ok();
    if !blocks.iter().any(is_public_key) {
        let request = Request::parse(&input).map_err(in_file)?;
        return Ok((request.public_key().clone(), Some(request)));
    }
    let key = PublicKey::parse(&input).map_err(in_file)?;
    if key.algorithm() != Algorithm::MlKem1024 {
        return Err("ML-DSA keys must prove possession with a certificate request".into());
    }
    Ok((key, None))
}

fn cmd_verify(trusted: &str, chain: &str, now: u64, json: bool) -> CliResult {
    at_most_one_stdin(&[trusted, chain])?;
    let anchors = load(trusted, Certificate::parse_all)?;
    let chain = load(chain, Certificate::parse_all)?;
    let anchor = pqcert::verify_chain(&chain, &anchors, now)?;

    let target = chain.first().ok_or("chain is empty")?;
    let mut report = describe_certificate(target.as_x509(), target.as_der());
    report.push(("trust_anchor", anchor.subject().to_string().into()));
    let report = render(&[report], json)?;
    if json {
        write_stdout(&report)
    } else {
        write_stdout(&format!("{GOOD}OK{GOOD:#}\n{report}"))
    }
}

// --- Reports ---

/// Labeled fields in display order.
type Report = Vec<(&'static str, Value)>;

/// Describe an object whether or not it conforms, so that `inspect` can be used
/// to find out why `verify` or `sign` rejects it.
fn describe(block: &Block) -> CliResult<Report> {
    let der = block.der.as_slice();
    if let Ok(cert) = x509_cert::Certificate::from_der(der) {
        Ok(describe_certificate(&cert, der))
    } else if let Ok(request) = CertReq::from_der(der) {
        Ok(describe_request(&request, der))
    } else if let Ok(spki) = SubjectPublicKeyInfoOwned::from_der(der) {
        Ok(describe_public_key(&spki, der))
    } else {
        Err("not a certificate, certificate request or public key".into())
    }
}

fn describe_certificate(cert: &x509_cert::Certificate, der: &[u8]) -> Report {
    let tbs = cert.tbs_certificate();
    let mut report: Report = vec![
        ("type", "certificate".into()),
        ("subject", tbs.subject().to_string().into()),
        ("issuer", tbs.issuer().to_string().into()),
        ("serial", hex(tbs.serial_number().as_bytes()).into()),
        ("not_before", tbs.validity().not_before.to_string().into()),
        ("not_after", tbs.validity().not_after.to_string().into()),
        (
            "key_algorithm",
            oid_name(&tbs.subject_public_key_info().algorithm.oid).into(),
        ),
        (
            "signature_algorithm",
            oid_name(&cert.signature_algorithm().oid).into(),
        ),
    ];
    if let Ok(extensions) = Extensions::decode(tbs.extensions().map_or(&[], Vec::as_slice)) {
        describe_extensions(&extensions, &mut report);
    }
    report.push(("sha384", hex(&Sha384::digest(der)).into()));
    report.push(("cnsa2", status(Certificate::from_der(der))));
    report
}

fn describe_request(request: &CertReq, der: &[u8]) -> Report {
    let mut report: Report = vec![
        ("type", "certificate request".into()),
        ("subject", request.info.subject.to_string().into()),
        (
            "key_algorithm",
            oid_name(&request.info.public_key.algorithm.oid).into(),
        ),
        (
            "signature_algorithm",
            oid_name(&request.algorithm.oid).into(),
        ),
    ];
    if let Ok(extensions) = pqcert::requested_extensions(&request.info) {
        describe_extensions(&extensions, &mut report);
    }
    let checked = Request::from_der(der).and_then(|request| request.subject().map(|_| request));
    if let Ok(request) = &checked {
        report.push(("key_id", hex(&request.public_key().key_id()).into()));
    }
    report.push(("cnsa2", status(checked)));
    report
}

fn describe_public_key(spki: &SubjectPublicKeyInfoOwned, der: &[u8]) -> Report {
    let mut report: Report = vec![
        ("type", "public key".into()),
        ("key_algorithm", oid_name(&spki.algorithm.oid).into()),
    ];
    let checked = PublicKey::from_der(der);
    if let Ok(key) = &checked {
        report.push(("key_id", hex(&key.key_id()).into()));
    }
    report.push(("cnsa2", status(checked)));
    report
}

fn describe_extensions(extensions: &Extensions, report: &mut Report) {
    let mut add = |key, value: Option<Value>| {
        report.extend(value.map(|value| (key, value)));
    };
    add("ca", Some(extensions.is_ca().into()));
    add("path_len", extensions.path_len().map(Value::from));
    add(
        "key_usage",
        (extensions.key_usage.as_ref()).map(|ku| {
            ku.value
                .0
                .into_iter()
                .map(|bit| format!("{bit:?}"))
                .collect()
        }),
    );
    add(
        "extended_key_usage",
        (extensions.purposes()).map(|purposes| purposes.iter().map(oid_name).collect()),
    );
    add(
        "alt_names",
        extensions.subject_alt_name.as_ref().map(|san| {
            let names = san.value.0.iter();
            names
                .map(|name| match AltName::from_general_name(name) {
                    Ok(Some(name)) => name.to_string(),
                    _ => format!("{name:?}"),
                })
                .collect()
        }),
    );
    add(
        "policies",
        extensions.policies.as_ref().map(|policies| {
            let policies = policies.value.0.iter();
            policies.map(|p| oid_name(&p.policy_identifier)).collect()
        }),
    );
    add(
        "subject_key_id",
        extensions.subject_key_id().map(|id| hex(id).into()),
    );
    add(
        "authority_key_id",
        extensions.authority_key_id().map(|id| hex(id).into()),
    );
    add(
        "other_extensions",
        (!extensions.other.is_empty()).then(|| {
            extensions
                .other
                .iter()
                .map(|e| oid_name(&e.extn_id))
                .collect()
        }),
    );
}

fn status<T>(result: pqcert::Result<T>) -> Value {
    match result {
        Ok(_) => "ok".into(),
        Err(e) => e.to_string().into(),
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn render(reports: &[Report], json: bool) -> CliResult<String> {
    if json {
        let to_object = |report: &Report| -> Map<_, _> {
            let fields = report.iter();
            fields.map(|(k, v)| (k.to_string(), v.clone())).collect()
        };
        let objects: Vec<_> = reports.iter().map(to_object).collect();
        return Ok(escape_json(&serde_json::to_string_pretty(&objects)?) + "\n");
    }
    let mut out = String::new();
    for (index, report) in reports.iter().enumerate() {
        if index > 0 {
            out.push('\n');
        }
        for (key, value) in report {
            let label = key.replace('_', " ");
            writeln!(out, "  {BOLD}{label:>19}{BOLD:#}  {}", render_value(value))?;
        }
    }
    Ok(out)
}

/// Strings may come from untrusted input, so anything unprintable is escaped.
fn render_value(value: &Value) -> String {
    match value {
        Value::String(text) => text
            .chars()
            .map(|c| match c {
                '\\' | '"' | '\'' => c.to_string(),
                _ => c.escape_debug().to_string(),
            })
            .collect(),
        Value::Array(items) => {
            let items: Vec<_> = items.iter().map(render_value).collect();
            items.join(", ")
        }
        other => other.to_string(),
    }
}

/// Escape everything outside printable ASCII. serde_json leaves DEL, C1
/// controls and bidirectional overrides as they are.
fn escape_json(json: &str) -> String {
    json.encode_utf16()
        .map(|unit| match u8::try_from(unit) {
            Ok(byte) if byte < 0x7f => char::from(byte).to_string(),
            _ => format!("\\u{unit:04x}"),
        })
        .collect()
}

// --- I/O ---

fn unix_time() -> CliResult<u64> {
    let since_epoch = SystemTime::now().duration_since(UNIX_EPOCH);
    Ok(since_epoch.map_err(|_| "clock is before 1970")?.as_secs())
}

fn at_most_one_stdin(paths: &[&str]) -> CliResult {
    if paths.iter().filter(|&&path| path == STDIN).count() > 1 {
        return Err("only one input can come from stdin".into());
    }
    Ok(())
}

fn load<T>(path: &str, parse: impl FnOnce(&[u8]) -> pqcert::Result<T>) -> CliResult<T> {
    parse(&read_input(path)?).map_err(|e| format!("{path}: {e}").into())
}

/// Read a file, or stdin for "-". The buffer is allocated once so that growing
/// it cannot leave copies of a private key behind.
fn read_input(path: &str) -> CliResult<Zeroizing<Vec<u8>>> {
    let reader: Box<dyn io::Read> = if path == STDIN {
        Box::new(io::stdin().lock())
    } else {
        Box::new(File::open(path).map_err(|e| format!("{path}: {e}"))?)
    };
    const LIMIT: usize = MAX_INPUT_LEN + 1;
    let mut buffer = Zeroizing::new(Vec::with_capacity(LIMIT));
    (reader.take(LIMIT as u64).read_to_end(&mut buffer)).map_err(|e| format!("{path}: {e}"))?;
    if buffer.len() > MAX_INPUT_LEN {
        return Err(format!("{path}: larger than {MAX_INPUT_LEN} bytes").into());
    }
    Ok(buffer)
}

/// Write to stdout, dropping styles unless it is a terminal.
fn write_stdout(text: &str) -> CliResult {
    let mut stdout = anstream::stdout().lock();
    match stdout
        .write_all(text.as_bytes())
        .and_then(|()| stdout.flush())
    {
        // A reader such as `head` may stop early.
        Err(e) if e.kind() != io::ErrorKind::BrokenPipe => Err(e.into()),
        _ => Ok(()),
    }
}

fn write_secret_file(path: &Path, contents: &[u8]) -> CliResult {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let result = options.open(path).and_then(|mut file| {
        file.write_all(contents)?;
        file.sync_all()
    });
    result.map_err(|e| format!("{}: {e}", path.display()).into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn untrusted_text_is_escaped() {
        let text = "a\u{1b}\u{7f}\u{9b}\u{202e}é\\,";
        assert_eq!(
            render_value(&text.into()),
            r"a\u{1b}\u{7f}\u{9b}\u{202e}é\,"
        );

        let json = escape_json(&serde_json::to_string(text).unwrap());
        assert!(json.bytes().all(|b| b.is_ascii_graphic()), "{json}");
        assert_eq!(serde_json::from_str::<String>(&json).unwrap(), text);
    }

    #[test]
    fn parses_durations() {
        assert_eq!(parse_duration("90d").unwrap().get(), 7_776_000);
        for text in [
            "",
            "d",
            "90",
            "0s",
            "-1d",
            "1.5h",
            "1w",
            "999999999999999999y",
        ] {
            assert!(parse_duration(text).is_err(), "{text}");
        }
    }

    #[test]
    fn cli_definition_is_consistent() {
        <Cli as clap::CommandFactory>::command().debug_assert();
    }
}
