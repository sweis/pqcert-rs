//! The `pqcert` command-line tool.

use std::error::Error;
use std::fmt::Write as _;
use std::fs::{File, OpenOptions};
use std::io::{self, Read as _, Write as _};
use std::num::NonZeroU64;
use std::time::{SystemTime, UNIX_EPOCH};

use clap::builder::styling::{AnsiColor, Effects, Style, Styles};
use clap::error::{ContextKind, ErrorKind};
use clap::{Args, CommandFactory as _, Parser, Subcommand};
use serde_json::{Map, Value};
use sha2::{Digest as _, Sha384};

use pqcert::der::asn1::ObjectIdentifier;
use pqcert::der::oid::db::rfc5280;
use pqcert::der::{DateTime, Decode as _};
use pqcert::mtc::{self, Log, Proof, TrustAnchorId, TrustedSubtree};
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
const BAD: Style = AnsiColor::Red.on_default().bold();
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
    #[command(after_help = "Example: pqcert generate-key my.key")]
    GenerateKey {
        /// New file that only its owner can read, or "-" for stdout.
        #[arg(value_parser = parse_new_keyfile)]
        keyfile: String,

        /// ml-dsa-87 or ml-kem-1024.
        #[arg(default_value_t = Algorithm::MlDsa87)]
        algorithm: Algorithm,
    },

    /// Get the public key from a private key.
    #[command(after_help = "Example: pqcert get-public-key my.key > my.pub")]
    GetPublicKey {
        /// Private key file.
        keyfile: String,
    },

    /// Create a self-signed certificate.
    #[command(after_help = "Example: pqcert self-sign ca.key 180d ca \"CN=Example Root\" > ca.crt")]
    SelfSign {
        /// Private key file.
        keyfile: String,

        #[command(flatten)]
        terms: TermsArgs,

        #[command(flatten)]
        subject: SubjectArgs,
    },

    /// Create a certificate signing request.
    #[command(
        after_help = "Example: pqcert request my.key server-auth CN=example.com dns:example.com > my.csr"
    )]
    Request {
        /// Private key file.
        keyfile: String,

        #[arg(value_parser = parse_usage, help = USAGE_HELP)]
        usage: Usage,

        #[command(flatten)]
        subject: SubjectArgs,
    },

    /// Issue a certificate for a request. Only the names come from the request.
    #[command(after_help = "Example: pqcert sign ca.key ca.crt 30d server-auth my.csr > my.crt")]
    Sign {
        #[command(flatten)]
        ca: CaArgs,

        #[command(flatten)]
        input: SignArgs,
    },

    /// Issue a certificate for an ML-KEM-1024 public key, which cannot sign a request.
    #[command(
        after_help = "Example: pqcert sign-key ca.key ca.crt 30d email-protection kem.pub CN=Alice > kem.crt"
    )]
    SignKey {
        #[command(flatten)]
        ca: CaArgs,

        #[command(flatten)]
        input: SignKeyArgs,
    },

    /// Verify a certificate chain against trusted CA certificates.
    #[command(after_help = "Example: pqcert verify ca.crt my.crt")]
    Verify {
        /// File with one or more trusted self-signed or Merkle Tree CA certificates.
        trusted: String,

        /// The certificate to verify, followed by any intermediate CAs in order.
        #[arg(default_value = STDIO)]
        chain: String,

        /// Trusted subtrees from "mtc landmark", for compact Merkle Tree Certificates.
        subtrees: Option<String>,

        /// Verify at this UTC time (e.g. "2030-01-01T00:00:00Z") instead of now.
        #[arg(long, value_parser = parse_time)]
        at: Option<DateTime>,

        /// Output as JSON.
        #[arg(long)]
        json: bool,
    },

    /// Show certificates, requests or public keys without trusting them.
    #[command(after_help = "Example: pqcert inspect my.csr")]
    Inspect {
        /// File to inspect.
        #[arg(default_value = STDIO)]
        file: String,

        /// Output as JSON.
        #[arg(long)]
        json: bool,
    },

    /// Operate a Merkle Tree CA. Uses SHA-256, so it is outside the CNSA 2.0 profile.
    #[command(subcommand)]
    Mtc(MtcCommand),
}

#[derive(Subcommand)]
enum MtcCommand {
    /// Create or renew the CA certificate. Do not use its key for any other CA.
    #[command(after_help = "Example: pqcert mtc ca mtc.key 180d 32473.1 > mtc.crt")]
    Ca {
        /// Private key file.
        keyfile: String,

        #[arg(value_parser = parse_duration, help = DURATION_HELP)]
        duration: NonZeroU64,

        /// CA ID: an OID below 1.3.6.1.4.1, without that prefix (e.g. "32473.1").
        id: TrustAnchorId,
    },

    /// Create an empty issuance log. Never reuse a log number.
    #[command(after_help = "Example: pqcert mtc new-log mtc.crt mtc.log")]
    NewLog {
        /// CA certificate file.
        ca_certfile: String,

        /// New log file.
        logfile: String,

        /// Log number. Increment it only to replace a lost or damaged log.
        #[arg(default_value_t = 1)]
        number: u16,
    },

    /// Log and issue a standalone certificate for a request.
    #[command(
        after_help = "Example: pqcert mtc sign mtc.key mtc.crt mtc.log 7d server-auth my.csr > my.crt"
    )]
    Sign {
        #[command(flatten)]
        ca: CaArgs,

        /// Log file.
        logfile: String,

        #[command(flatten)]
        input: SignArgs,
    },

    /// Log and issue a standalone certificate for an ML-KEM-1024 public key.
    #[command(
        after_help = "Example: pqcert mtc sign-key mtc.key mtc.crt mtc.log 7d email-protection kem.pub CN=Alice > kem.crt"
    )]
    SignKey {
        #[command(flatten)]
        ca: CaArgs,

        /// Log file.
        logfile: String,

        #[command(flatten)]
        input: SignKeyArgs,
    },

    /// Add a landmark and print the subtrees that verifiers should trust.
    #[command(after_help = "Example: pqcert mtc landmark mtc.log > subtrees.txt")]
    Landmark {
        /// Log file.
        logfile: String,
    },

    /// Convert a certificate to its landmark-relative form, which has no signature.
    #[command(after_help = "Example: pqcert mtc compact mtc.log my.crt > compact.crt")]
    Compact {
        /// Log file.
        logfile: String,

        /// Certificate file.
        #[arg(default_value = STDIO)]
        certfile: String,
    },
}

#[derive(Args)]
struct SignArgs {
    #[command(flatten)]
    terms: TermsArgs,

    /// Certificate request file.
    #[arg(default_value = STDIO)]
    request: String,
}

impl SignArgs {
    fn load(self) -> CliResult<(PublicKey, Template)> {
        let request = load(&self.request, Request::parse)?;
        let template = self.terms.into_issued_template(request.subject().clone())?;
        Ok((request.public_key().clone(), template))
    }
}

#[derive(Args)]
struct SignKeyArgs {
    #[command(flatten)]
    terms: TermsArgs,

    /// Public key file.
    public_keyfile: String,

    #[command(flatten)]
    subject: SubjectArgs,
}

impl SignKeyArgs {
    fn load(self) -> CliResult<(PublicKey, Template)> {
        let public_key = load(&self.public_keyfile, PublicKey::parse)?;
        if public_key.algorithm() != Algorithm::MlKem1024 {
            return Err("ML-DSA keys must prove possession with a certificate request".into());
        }
        Ok((
            public_key,
            self.terms.into_issued_template(self.subject.into())?,
        ))
    }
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
    #[arg(value_parser = parse_duration, help = DURATION_HELP)]
    duration: NonZeroU64,

    #[arg(value_parser = parse_usage, help = USAGE_HELP)]
    usage: Usage,
}

impl TermsArgs {
    fn into_template(self, subject: Subject) -> CliResult<Template> {
        let (not_before, not_after) = validity_from_now(self.duration)?;
        Ok(Template {
            subject,
            usage: self.usage,
            not_before,
            not_after,
        })
    }

    fn into_issued_template(mut self, subject: Subject) -> CliResult<Template> {
        self.usage = with_default_path_len(self.usage);
        self.into_template(subject)
    }
}

/// `ca` means `ca:0`, except in a root, which must not have a path length.
fn with_default_path_len(usage: Usage) -> Usage {
    match usage {
        Usage::Ca { path_len } => Usage::Ca {
            path_len: path_len.or(Some(0)),
        },
        end_entity => end_entity,
    }
}

/// notAfter is inclusive, so the period ends a second before now + duration.
fn validity_from_now(seconds: NonZeroU64) -> CliResult<(u64, u64)> {
    let now = unix_time()?;
    Ok((now, now.saturating_add(seconds.get().saturating_sub(1))))
}

#[derive(Args)]
struct SubjectArgs {
    #[arg(value_parser = parse_subject, help = SUBJECT_HELP)]
    subject: Name,

    #[arg(value_parser = parse_alt_name, help = ALT_NAMES_HELP)]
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

const DURATION_HELP: &str = "\
How long the certificate is valid, at most 180 days:
  30m  minutes
  12h  hours
  90d  days";

const USAGE_HELP: &str = "\
What the key may be used for:
  ca                root CA when self-signing, otherwise the same as ca:0
  ca:N              CA with at most N CA levels below it, from 0 to 4
  server-auth       TLS server
  client-auth       TLS client
  code-signing      code signing
  email-protection  S/MIME
  time-stamping     time stamping (cannot be combined)
  ocsp-signing      OCSP responder
  1.2.3.4           any other purpose, as a dotted OID
Combine purposes with commas: server-auth,client-auth";

const SUBJECT_HELP: &str = "\
Distinguished name: KEY=value pairs separated by commas
  CN=example.com
  \"CN=Example Root,O=Example Inc,C=US\"
  \"CN=Example Root,O=Example\\, Inc\"  (escaped comma)
Common keys: CN (common name), O (organization), OU (unit),
L (locality), ST (state), C (two-letter country code)";

const ALT_NAMES_HELP: &str = "\
Alternative names, separated by spaces:
  dns:example.com  \"dns:*.example.com\"
  ip:192.0.2.1  ip:2001:db8::1
  email:alice@example.com
  uri:spiffe://example.com/service";

fn parse_usage(text: &str) -> Result<Usage, String> {
    let usage = match text.split_once(':') {
        Some(("ca", path_len)) => (path_len.parse().ok())
            .filter(|&path_len| path_len <= pqcert::MAX_PATH_LEN)
            .map(|path_len| Usage::Ca {
                path_len: Some(path_len),
            }),
        _ if text == "ca" => Some(Usage::Ca { path_len: None }),
        _ => (text.split(',').map(parse_purpose).collect::<Option<_>>())
            .map(|purposes| Usage::EndEntity { purposes }),
    };
    usage.ok_or_else(|| format!("unknown usage\n\n{USAGE_HELP}"))
}

fn parse_purpose(text: &str) -> Option<ObjectIdentifier> {
    let known = PURPOSES.iter().find(|(name, _)| *name == text);
    known.map(|&(_, oid)| oid).or_else(|| text.parse().ok())
}

/// Parse a duration such as "90d" into seconds.
fn parse_duration(text: &str) -> Result<NonZeroU64, String> {
    [('m', 60), ('h', 3600), ('d', 86_400)]
        .into_iter()
        .find_map(|(unit, seconds)| {
            let count: u64 = text.strip_suffix(unit)?.parse().ok()?;
            NonZeroU64::new(count.checked_mul(seconds)?)
        })
        .ok_or_else(|| format!("expected a positive number and a unit\n\n{DURATION_HELP}"))
}

fn parse_subject(text: &str) -> Result<Name, String> {
    pqcert::parse_name(text).map_err(|e| format!("{e}\n\n{SUBJECT_HELP}"))
}

fn parse_alt_name(text: &str) -> Result<AltName, String> {
    text.parse().map_err(|e| format!("{e}\n\n{ALT_NAMES_HELP}"))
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
    let cli = Cli::try_parse().unwrap_or_else(|e| exit_with_usage(&e));
    if let Err(e) = run(cli.command) {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

/// clap only names missing arguments. Show the command's help as well, because
/// it lists the values that they accept.
fn exit_with_usage(error: &clap::Error) -> ! {
    if error.kind() != ErrorKind::MissingRequiredArgument {
        error.exit();
    }
    let mut command = Cli::command();
    command.build();
    for arg in std::env::args_os().skip(1) {
        match command.find_subcommand(arg) {
            Some(subcommand) => command = subcommand.clone(),
            None => break,
        }
    }
    let missing = error.get(ContextKind::InvalidArg);
    let missing = missing.map(ToString::to_string).unwrap_or_default();
    anstream::eprintln!("{BAD}error:{BAD:#} missing {missing}\n");
    anstream::eprint!("{}", command.render_help().ansi());
    std::process::exit(error.exit_code());
}

fn run(command: Command) -> CliResult {
    match command {
        Command::GenerateKey { keyfile, algorithm } => {
            let pem = PrivateKey::generate(algorithm)?.to_pem()?;
            if keyfile == STDIO {
                write_stdout(&pem)
            } else {
                write_new_file(&keyfile, pem.as_bytes())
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
            let usage = with_default_path_len(usage);
            write_stdout(&Request::new(&key, &subject.into(), &usage)?.to_pem()?)
        }
        Command::Sign { ca, input } => issue(ca.load(&input.request)?, input.load()?),
        Command::SignKey { ca, input } => issue(ca.load(&input.public_keyfile)?, input.load()?),
        Command::Verify {
            trusted,
            chain,
            subtrees,
            at,
            json,
        } => {
            let now = at.map_or_else(unix_time, |at| Ok(at.unix_duration().as_secs()))?;
            cmd_verify(&trusted, &chain, subtrees.as_deref(), now, json)
        }
        Command::Inspect { file, json } => {
            let blocks = load(&file, pqcert::decode_blocks)?;
            let reports = blocks.iter().map(describe).collect::<CliResult<Vec<_>>>()?;
            write_stdout(&render(&reports, json)?)
        }
        Command::Mtc(command) => run_mtc(command),
    }
}

fn issue(
    (ca_key, ca_cert): (PrivateKey, Certificate),
    (public_key, template): (PublicKey, Template),
) -> CliResult {
    write_stdout(&pqcert::issue(&ca_key, &ca_cert, &public_key, &template)?.to_pem()?)
}

fn run_mtc(command: MtcCommand) -> CliResult {
    match command {
        MtcCommand::Ca {
            keyfile,
            duration,
            id,
        } => {
            let key = load(&keyfile, PrivateKey::parse)?;
            let (not_before, not_after) = validity_from_now(duration)?;
            let cert = mtc::create_ca(key.public_key(), &id, not_before, not_after)?;
            write_stdout(&cert.to_pem()?)
        }
        MtcCommand::NewLog {
            ca_certfile,
            logfile,
            number,
        } => {
            let ca_cert = load(&ca_certfile, Certificate::parse)?;
            write_new_file(&logfile, Log::create(&ca_cert, number)?.as_bytes())
        }
        MtcCommand::Sign { ca, logfile, input } => {
            mtc_issue(ca.load(&input.request)?, &logfile, input.load()?)
        }
        MtcCommand::SignKey { ca, logfile, input } => {
            mtc_issue(ca.load(&input.public_keyfile)?, &logfile, input.load()?)
        }
        MtcCommand::Landmark { logfile } => {
            let (file, mut log) = lock_log(&logfile)?;
            log.add_landmark(|line| append_line(&file, line))?;
            let subtrees = log.active_subtrees(unix_time()?)?;
            write_stdout(
                &subtrees
                    .iter()
                    .map(|s| format!("{s}\n"))
                    .collect::<String>(),
            )
        }
        MtcCommand::Compact { logfile, certfile } => {
            // Read the certificate first: it may be piped from a command that holds the lock.
            let cert = load(&certfile, Certificate::parse)?;
            write_stdout(&read_log(&logfile)?.landmark_relative(&cert)?.to_pem()?)
        }
    }
}

fn mtc_issue(
    (ca_key, ca_cert): (PrivateKey, Certificate),
    logfile: &str,
    (public_key, template): (PublicKey, Template),
) -> CliResult {
    let (file, mut log) = lock_log(logfile)?;
    let append = |line: &str| append_line(&file, line);
    let cert = log.issue(&ca_key, &ca_cert, &public_key, &template, append)?;
    write_stdout(&cert.to_pem()?)
}

fn cmd_verify(
    trusted: &str,
    chain: &str,
    subtrees: Option<&str>,
    now: u64,
    json: bool,
) -> CliResult {
    at_most_one_stdin(&[trusted, chain, subtrees.unwrap_or_default()])?;
    let subtrees = subtrees.map(|path| load(path, TrustedSubtree::parse_all));
    let subtrees = subtrees.transpose()?.unwrap_or_default();
    let anchors = load(trusted, Certificate::parse_all)?;
    let chain = load(chain, Certificate::parse_all)?;
    let anchor = pqcert::verify_chain_with_subtrees(&chain, &anchors, &subtrees, now)?;

    let target = chain.first().ok_or("chain is empty")?;
    let mut report = describe_certificate(target.as_x509(), target.as_der());
    if !anchor.is_cnsa2() {
        // The target may be signed directly by a CA below a Merkle Tree CA.
        report.retain(|(key, _)| *key != "cnsa2");
        report.push(("cnsa2", NOT_CNSA2.into()));
    }
    report.push(("trust_anchor", display_name(anchor.subject())));
    let report = render(&[report], json)?;
    if json {
        write_stdout(&report)
    } else {
        write_stdout(&format!("{GOOD}OK{GOOD:#}\n{report}"))
    }
}

// --- Reports ---

const NOT_CNSA2: &str = "no: Merkle tree with SHA-256";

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
        ("subject", display_name(tbs.subject())),
        ("issuer", display_name(tbs.issuer())),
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
    let checked = Certificate::from_der(der);
    if let Some(proof) = checked.as_ref().ok().and_then(Certificate::mtc_proof) {
        describe_proof(proof, &mut report);
    }
    report.push(("sha384", hex(&Sha384::digest(der)).into()));
    report.push(match checked {
        Ok(cert) if !cert.is_cnsa2() => ("cnsa2", NOT_CNSA2.into()),
        other => ("cnsa2", status(other)),
    });
    report
}

fn describe_proof(proof: &Proof, report: &mut Report) {
    let cosigners = proof.cosignatures.iter().map(|c| {
        TrustAnchorId::from_bytes(&c.cosigner_id)
            .map_or_else(|_| hex(&c.cosigner_id), |id| id.to_string())
    });
    let subtree = format!("[{}, {})", proof.subtree.start, proof.subtree.end);
    report.extend([
        ("mtc_log", proof.log_number.into()),
        ("mtc_index", proof.index.into()),
        ("mtc_subtree", subtree.into()),
        ("mtc_cosigners", cosigners.collect()),
    ]);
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
        "mtc_serials",
        (extensions.mtc_ca.as_ref())
            .map(|ca| format!("{:x} to {:x}", ca.value.min_serial, ca.value.max_serial).into()),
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

fn display_name(name: &Name) -> Value {
    TrustAnchorId::from_name(name)
        .map_or_else(|_| name.to_string(), |id| format!("trust anchor ID {id}"))
        .into()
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

/// Read an issuance log in order to append to it. The lock lasts until the file is closed.
fn lock_log(path: &str) -> CliResult<(File, Log)> {
    let open = || {
        let file = OpenOptions::new().read(true).append(true).open(path)?;
        file.lock()?;
        let log = Log::read(io::BufReader::new(&file))?;
        pqcert::Result::Ok((file, log))
    };
    open().map_err(|e| format!("{path}: {e}").into())
}

fn read_log(path: &str) -> CliResult<Log> {
    let read = || {
        let file = File::open(path)?;
        file.lock_shared()?;
        Log::read(io::BufReader::new(file))
    };
    read().map_err(|e| format!("{path}: {e}").into())
}

fn append_line(mut file: &File, line: &str) -> io::Result<()> {
    file.write_all(line.as_bytes())?;
    file.sync_all()
}

/// Make the creation of a file durable. Only Unix can open directories.
fn sync_parent(path: &str) -> io::Result<()> {
    match std::fs::canonicalize(path)?.parent() {
        Some(parent) if cfg!(unix) => File::open(parent)?.sync_all(),
        _ => Ok(()),
    }
}

/// Create a file that only its owner can read.
fn write_new_file(path: &str, contents: &[u8]) -> CliResult {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let result = options.open(path).and_then(|mut file| {
        file.write_all(contents)?;
        file.sync_all()?;
        sync_parent(path)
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
        for (text, days) in [("24h", 1), ("1440m", 1), ("90d", 90)] {
            assert_eq!(parse_duration(text).unwrap().get(), days * 86_400);
        }
        for text in [
            "",
            "d",
            "90",
            "0m",
            "-1d",
            "1.5h",
            "2w",
            "60s",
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
        assert_eq!(parse_usage("ca:4"), Ok(Usage::Ca { path_len: Some(4) }));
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
            "ca:5",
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
        assert!(USAGE_HELP.contains(&format!("from 0 to {}", pqcert::MAX_PATH_LEN)));
        assert!(DURATION_HELP.contains(&pqcert::MAX_LIFETIME_DAYS.to_string()));
    }

    #[test]
    fn cli_definition_is_consistent() {
        Cli::command().debug_assert();
    }
}
