//! The `pqcert` command-line tool.

use std::error::Error;
use std::fmt::Write as _;
use std::fs::{File, OpenOptions};
use std::io::{self, Read as _, Write as _};
use std::num::NonZeroU64;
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
const STDIO: &str = "-";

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
    after_help = "Inputs may be PEM or DER. Use \"-\" to read from stdin. Output is PEM on stdout.",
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
        /// New file that only its owner can read, or "-" for stdout.
        #[arg(value_parser = parse_new_keyfile)]
        keyfile: String,

        /// ml-dsa-87 or ml-kem-1024.
        #[arg(default_value_t = Algorithm::MlDsa87)]
        algorithm: Algorithm,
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

        #[command(flatten)]
        terms: TermsArgs,

        #[command(flatten)]
        subject: SubjectArgs,
    },

    /// Create a certificate signing request.
    Request {
        /// Private key file.
        keyfile: String,

        #[arg(value_parser = parse_usage, help = USAGE_HELP)]
        usage: Usage,

        #[command(flatten)]
        subject: SubjectArgs,
    },

    /// Issue a certificate for a request. Only the names come from the request.
    Sign {
        #[command(flatten)]
        ca: CaArgs,

        #[command(flatten)]
        terms: TermsArgs,

        /// Certificate request file.
        #[arg(default_value = STDIO)]
        request: String,
    },

    /// Issue a certificate for an ML-KEM-1024 public key, which cannot sign a request.
    SignKey {
        #[command(flatten)]
        ca: CaArgs,

        #[command(flatten)]
        terms: TermsArgs,

        /// Public key file.
        public_keyfile: String,

        #[command(flatten)]
        subject: SubjectArgs,
    },

    /// Verify a certificate chain against trusted self-signed certificates.
    Verify {
        /// File with one or more trusted self-signed certificates.
        trusted: String,

        /// The certificate to verify, followed by any intermediate CAs in order.
        #[arg(default_value = STDIO)]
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
        #[arg(default_value = STDIO)]
        file: String,

        /// Output as JSON.
        #[arg(long)]
        json: bool,
    },
}

#[derive(Args)]
struct CaArgs {
    /// CA private key file.
    ca_keyfile: String,

    /// CA certificate file.
    ca_certfile: String,
}

impl CaArgs {
    /// `subject_file` is the other input of the command.
    fn load(&self, subject_file: &str) -> CliResult<(PrivateKey, Certificate)> {
        at_most_one_stdin(&[&self.ca_keyfile, &self.ca_certfile, subject_file])?;
        let key = load(&self.ca_keyfile, PrivateKey::parse)?;
        Ok((key, load(&self.ca_certfile, Certificate::parse)?))
    }
}

#[derive(Args)]
struct TermsArgs {
    /// Validity in seconds, hours or days (e.g. "600s", "12h", "90d"). At most 180 days.
    #[arg(value_parser = parse_duration)]
    duration: NonZeroU64,

    #[arg(value_parser = parse_usage, help = USAGE_HELP)]
    usage: Usage,
}

impl TermsArgs {
    fn into_template(self, subject: Subject) -> CliResult<Template> {
        let not_before = unix_time()?;
        Ok(Template {
            subject,
            usage: self.usage,
            not_before,
            // notAfter is inclusive, so the period ends a second before now + duration.
            not_after: not_before.saturating_add(self.duration.get().saturating_sub(1)),
        })
    }
}

#[derive(Args)]
struct SubjectArgs {
    /// Distinguished name (e.g. "CN=example.com,O=Example,C=US").
    #[arg(value_parser = pqcert::parse_name)]
    subject: Name,

    /// Alternative names: dns:NAME, ip:ADDRESS, email:ADDRESS or uri:URI.
    alt_names: Vec<AltName>,
}

impl From<SubjectArgs> for Subject {
    fn from(args: SubjectArgs) -> Self {
        Self {
            name: args.subject,
            alt_names: args.alt_names,
        }
    }
}

const USAGE_HELP: &str = "\"ca\", \"ca:N\" to allow at most N CAs below it, or a comma-separated \
    list of server-auth, client-auth, code-signing, email-protection, time-stamping, \
    ocsp-signing or dotted OIDs";

fn parse_usage(text: &str) -> Result<Usage, String> {
    let usage = match text.split_once(':') {
        Some(("ca", path_len)) => path_len.parse().ok().map(|path_len| Usage::Ca {
            path_len: Some(path_len),
        }),
        _ if text == "ca" => Some(Usage::Ca { path_len: None }),
        _ => (text.split(',').map(parse_purpose).collect::<Option<_>>())
            .map(|purposes| Usage::EndEntity { purposes }),
    };
    usage.ok_or_else(|| format!("expected {USAGE_HELP}"))
}

fn parse_purpose(text: &str) -> Option<ObjectIdentifier> {
    let known = PURPOSES.iter().find(|(name, _)| *name == text);
    known.map(|&(_, oid)| oid).or_else(|| text.parse().ok())
}

/// Parse a duration such as "90d" into seconds. There is no "m" because "6m"
/// could mean minutes or months.
fn parse_duration(text: &str) -> Result<NonZeroU64, &'static str> {
    [('s', 1), ('h', 3600), ('d', 86_400)]
        .into_iter()
        .find_map(|(unit, seconds)| {
            let count: u64 = text.strip_suffix(unit)?.parse().ok()?;
            NonZeroU64::new(count.checked_mul(seconds)?)
        })
        .ok_or("expected a positive number followed by s, h or d")
}

/// Catch `generate-key ml-kem-1024`, which would write an ML-DSA key to that file.
fn parse_new_keyfile(text: &str) -> Result<String, &'static str> {
    match text.parse::<Algorithm>() {
        Ok(_) => Err("the file name comes before the algorithm"),
        Err(_) => Ok(text.into()),
    }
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
        Command::GenerateKey { keyfile, algorithm } => {
            let pem = PrivateKey::generate(algorithm)?.to_pem()?;
            if keyfile == STDIO {
                write_stdout(&pem)
            } else {
                write_secret_file(&keyfile, pem.as_bytes())
            }
        }
        Command::GetPublicKey { keyfile } => {
            write_stdout(&load(&keyfile, PrivateKey::parse)?.public_key().to_pem()?)
        }
        Command::SelfSign {
            keyfile,
            terms,
            subject,
        } => {
            let key = load(&keyfile, PrivateKey::parse)?;
            let template = terms.into_template(subject.into())?;
            write_stdout(&pqcert::self_sign(&key, &template)?.to_pem()?)
        }
        Command::Request {
            keyfile,
            usage,
            subject,
        } => {
            let key = load(&keyfile, PrivateKey::parse)?;
            write_stdout(&Request::new(&key, &subject.into(), &usage)?.to_pem()?)
        }
        Command::Sign { ca, terms, request } => {
            let (ca_key, ca_cert) = ca.load(&request)?;
            let request = load(&request, Request::parse)?;
            let template = terms.into_template(request.subject().clone())?;
            let cert = pqcert::issue(&ca_key, &ca_cert, request.public_key(), &template)?;
            write_stdout(&cert.to_pem()?)
        }
        Command::SignKey {
            ca,
            terms,
            public_keyfile,
            subject,
        } => {
            let (ca_key, ca_cert) = ca.load(&public_keyfile)?;
            let public_key = load(&public_keyfile, PublicKey::parse)?;
            if public_key.algorithm() != Algorithm::MlKem1024 {
                return Err("ML-DSA keys must prove possession with a certificate request".into());
            }
            let template = terms.into_template(subject.into())?;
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
    let checked = Request::from_der(der);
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
    if paths.iter().filter(|&&path| path == STDIO).count() > 1 {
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
    let reader: Box<dyn io::Read> = if path == STDIO {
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

fn write_secret_file(path: &str, contents: &[u8]) -> CliResult {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let result = options.open(path).and_then(|mut file| {
        file.write_all(contents)?;
        file.sync_all()
    });
    result.map_err(|e| format!("{path}: {e}").into())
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
            "6m",
            "1y",
            "999999999999999999d",
        ] {
            assert!(parse_duration(text).is_err(), "{text}");
        }
    }

    #[test]
    fn parses_usages() {
        assert_eq!(parse_usage("ca"), Ok(Usage::Ca { path_len: None }));
        assert_eq!(parse_usage("ca:0"), Ok(Usage::Ca { path_len: Some(0) }));
        let purposes = vec![rfc5280::ID_KP_SERVER_AUTH, "1.2.3".parse().unwrap()];
        assert_eq!(
            parse_usage("server-auth,1.2.3"),
            Ok(Usage::EndEntity { purposes })
        );
        for text in [
            "",
            "CA",
            "ca:",
            "ca:-1",
            "ca:256",
            "ca,server-auth",
            "server-auth,",
        ] {
            assert!(parse_usage(text).is_err(), "{text}");
        }
    }

    #[test]
    fn help_matches_the_code() {
        assert!(PURPOSES.iter().all(|(name, _)| USAGE_HELP.contains(name)));
        assert_eq!(pqcert::MAX_LIFETIME_DAYS, 180, "update the duration help");
    }

    #[test]
    fn cli_definition_is_consistent() {
        <Cli as clap::CommandFactory>::command().debug_assert();
    }
}
