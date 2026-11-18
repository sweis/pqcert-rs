import Pqcert.Basic

/-!
# Data types and assumed primitives

The values that the `der` and `x509-cert` crates hand to pqcert, the library's input
types, and the functions that the model takes as parameters. Both the model and the
specifications build on this file.
-/

namespace Pqcert

namespace Oid
def mlDsa87 : Oid := [2, 16, 840, 1, 101, 3, 4, 3, 19]
def mlKem1024 : Oid := [2, 16, 840, 1, 101, 3, 4, 4, 3]
def unsigned : Oid := [1, 3, 6, 1, 5, 5, 7, 6, 36]
def mtcProof : Oid := [1, 3, 6, 1, 5, 5, 7, 6, 67]

def subjectKeyId : Oid := [2, 5, 29, 14]
def keyUsage : Oid := [2, 5, 29, 15]
def subjectAltName : Oid := [2, 5, 29, 17]
def basicConstraints : Oid := [2, 5, 29, 19]
def nameConstraints : Oid := [2, 5, 29, 30]
def policies : Oid := [2, 5, 29, 32]
def policyMappings : Oid := [2, 5, 29, 33]
def authorityKeyId : Oid := [2, 5, 29, 35]
def policyConstraints : Oid := [2, 5, 29, 36]
def extendedKeyUsage : Oid := [2, 5, 29, 37]
def inhibitAnyPolicy : Oid := [2, 5, 29, 54]
def ipAddrBlocks : Oid := [1, 3, 6, 1, 5, 5, 7, 1, 7]
def autonomousSysIds : Oid := [1, 3, 6, 1, 5, 5, 7, 1, 8]
def proxyCertInfo : Oid := [1, 3, 6, 1, 5, 5, 7, 1, 14]
def ipAddrBlocksV2 : Oid := [1, 3, 6, 1, 5, 5, 7, 1, 28]
def autonomousSysIdsV2 : Oid := [1, 3, 6, 1, 5, 5, 7, 1, 29]
def mtcCa : Oid := [1, 3, 6, 1, 5, 5, 7, 1, 38]

def anyExtendedKeyUsage : Oid := [2, 5, 29, 37, 0]
def serverAuth : Oid := [1, 3, 6, 1, 5, 5, 7, 3, 1]
def clientAuth : Oid := [1, 3, 6, 1, 5, 5, 7, 3, 2]
def codeSigning : Oid := [1, 3, 6, 1, 5, 5, 7, 3, 3]
def emailProtection : Oid := [1, 3, 6, 1, 5, 5, 7, 3, 4]
def timeStamping : Oid := [1, 3, 6, 1, 5, 5, 7, 3, 8]
def ocspSigning : Oid := [1, 3, 6, 1, 5, 5, 7, 3, 9]
end Oid

/-- A distinguished name: the encoding of each RDN, in order. -/
abbrev Name := List Bytes

/-- The placeholder issuer of RFC 9925 section 3.2: id-rdna-unsigned with an empty value. -/
def unsignedIssuer : Name :=
  [[0x31, 0x0e, 0x30, 0x0c, 0x06, 0x08, 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x19, 0x01, 0x0c, 0x00]]

structure AlgorithmIdentifier where
  oid : Oid
  parameters : Option Bytes
  deriving DecidableEq

structure BitString where
  unusedBits : Nat
  bytes : Bytes
  deriving DecidableEq

structure SubjectPublicKeyInfo where
  algorithm : AlgorithmIdentifier
  key : BitString
  deriving DecidableEq

/-- X.690 section 8.3.2: an INTEGER has at least one octet and no redundant first octet. -/
def isMinimalInteger : Bytes → Bool
  | [] => false
  | [_] => true
  | a :: b :: _ => !(a == 0 && b < 0x80) && !(a == 0xff && b ≥ 0x80)

/-- The content octets of a DER INTEGER. -/
structure Integer where
  octets : Bytes
  minimal : isMinimalInteger octets = true
  deriving DecidableEq

inductive KeyUsageBit where
  | digitalSignature | nonRepudiation | keyEncipherment | dataEncipherment | keyAgreement
  | keyCertSign | cRLSign | encipherOnly | decipherOnly
  deriving DecidableEq

inductive GeneralName where
  | rfc822Name (text : Bytes)
  | dnsName (text : Bytes)
  | directoryName (name : Name)
  | uri (text : Bytes)
  | ipAddress (octets : Bytes)
  | registeredId (encoded : Bytes)
  /-- otherName or ediPartyName. -/
  | other (encoded : Bytes)
  deriving DecidableEq

structure BasicConstraints where
  ca : Bool
  pathLen : Option Nat
  deriving DecidableEq

structure AuthorityKeyIdentifier where
  keyIdentifier : Option Bytes
  certIssuer : Option (List GeneralName)
  certSerial : Option Integer
  deriving DecidableEq

/-- The extension that marks the certificate of a Merkle Tree CA. -/
structure MtcCa where
  signatureAlgorithm : AlgorithmIdentifier
  minSerial : Nat
  maxSerial : Nat
  deriving DecidableEq

/-- An extension's identifier together with the result of decoding its value. -/
inductive ExtensionValue where
  | basicConstraints (value : BasicConstraints)
  | keyUsage (bits : List KeyUsageBit)
  | extendedKeyUsage (purposes : List Oid)
  | subjectAltName (names : List GeneralName)
  | subjectKeyId (id : Bytes)
  | authorityKeyId (value : AuthorityKeyIdentifier)
  /-- Policy identifiers. Qualifiers are never read. -/
  | policies (oids : List Oid)
  | mtcCa (value : MtcCa)
  /-- One of the extensions above whose value `decode_canonical` rejects. -/
  | malformed (oid : Oid) (error : Error)
  /-- Any other extension. Its value is never read. -/
  | other (oid : Oid)
  deriving DecidableEq

def ExtensionValue.oid : ExtensionValue → Oid
  | basicConstraints _ => .basicConstraints
  | keyUsage _ => .keyUsage
  | extendedKeyUsage _ => .extendedKeyUsage
  | subjectAltName _ => .subjectAltName
  | subjectKeyId _ => .subjectKeyId
  | authorityKeyId _ => .authorityKeyId
  | policies _ => .policies
  | mtcCa _ => .mtcCa
  | malformed oid _ | other oid => oid

structure Extension where
  critical : Bool
  value : ExtensionValue
  deriving DecidableEq

abbrev Extension.oid (e : Extension) : Oid := e.value.oid

/-- Models `x509_cert::TbsCertificate`. Times are seconds since the Unix epoch. -/
structure TbsCertificate where
  /-- The encoded INTEGER, so 2 means version 3. -/
  version : Nat
  serial : Integer
  signature : AlgorithmIdentifier
  issuer : Name
  notBefore : Nat
  notAfter : Nat
  subject : Name
  publicKey : SubjectPublicKeyInfo
  issuerUniqueId : Option BitString
  subjectUniqueId : Option BitString
  /-- Empty when the field is absent. -/
  extensions : List Extension
  deriving DecidableEq

/-- Models `x509_cert::Certificate`. With `tbsDer`, a value determines the whole
encoding, so equality here is equality of DER. -/
structure X509 extends TbsCertificate where
  /-- The encoded TBSCertificate, which is the signed message. -/
  tbsDer : Bytes
  signatureAlgorithm : AlgorithmIdentifier
  signatureValue : BitString
  deriving DecidableEq

/-- Models `Algorithm`. -/
inductive Algorithm where
  | mlDsa87 | mlKem1024
  deriving DecidableEq

/-- Models `PublicKey`. -/
structure PublicKey where
  algorithm : Algorithm
  bytes : Bytes
  deriving DecidableEq

/-- Models `PrivateKey`. -/
structure PrivateKey where
  seed : Bytes
  publicKey : PublicKey

/-- Models `AltName`. Text is held as UTF-8 and addresses as octets. -/
inductive AltName where
  | dns (text : Bytes)
  | ip (octets : Bytes)
  | email (text : Bytes)
  | uri (text : Bytes)
  deriving DecidableEq

/-- Models `Subject`. -/
structure Subject where
  name : Name
  altNames : List AltName

/-- Models `Usage`. -/
inductive Usage where
  | ca (pathLen : Option Nat)
  | endEntity (purposes : List Oid)

/-- Models `Template`. -/
structure Template where
  subject : Subject
  usage : Usage
  notBefore : Nat
  notAfter : Nat

/-- Models `x509_cert::request::CertReq`. -/
structure CertReq where
  subject : Name
  publicKey : SubjectPublicKeyInfo
  /-- Every value of every extensionRequest attribute, decoded as a list of extensions. -/
  extensionRequests : List (Result (List Extension))
  /-- The encoded CertificationRequestInfo, which is the signed message. -/
  infoDer : Bytes
  signatureAlgorithm : AlgorithmIdentifier
  signatureValue : BitString

/-- Models `Request`. -/
structure Request where
  subject : Subject
  publicKey : PublicKey

/-- Models `TrustedSubtree`. Only `verify_proof` reads its contents. -/
abbrev TrustedSubtree := Bytes

/-- Everything the model assumes. Each theorem holds for every choice of these. -/
structure Primitives where
  /-- ML-DSA-87 verification with the empty context. False if the signature does not decode. -/
  verify : (publicKey message signature : Bytes) → Bool
  /-- ML-DSA-87 signing with the empty context, including its random input. -/
  sign : (seed message : Bytes) → Option Bytes
  /-- The checks in `PublicKey::new`. -/
  checkKey : Algorithm → Bytes → Result Unit
  /-- `PublicKey::key_id` -/
  keyId : Bytes → Bytes
  /-- `check_name` -/
  checkName : Name → Result Unit
  /-- `names_are_similar` -/
  namesAreSimilar : Name → Name → Bool
  namesAreSimilar_refl : ∀ name, namesAreSimilar name name = true
  /-- The dNSName check in `AltName::from_general_name` -/
  isDnsName : Bytes → Bool
  /-- `is_email` -/
  isEmail : Bytes → Bool
  /-- `is_uri` -/
  isUri : Bytes → Bool
  /-- `check_oid` -/
  isCanonicalOid : Bytes → Bool
  /-- `TrustAnchorId::from_name` -/
  checkTrustAnchorName : Name → Result Unit
  /-- `Proof::decode` -/
  decodeProof : (serial : Integer) → (signatureValue : Bytes) → Result Unit
  /-- `verify_proof` after its first check -/
  verifyProof : (cert ca : X509) → List TrustedSubtree → Result Unit
  /-- `TbsCertificate::to_der` in `issue.rs` -/
  encodeTbs : TbsCertificate → Bytes
  /-- Whether `decode_canonical` accepts a certificate we built and each of its extension
  values. It can refuse, for example over `MAX_DER_LEN` or when a purpose in the template
  is a non-canonical OID, which `Oid` cannot express. When it accepts, the model takes the
  decoded fields to be the ones that were encoded. -/
  decodeOwn : X509 → Result Unit

end Pqcert
