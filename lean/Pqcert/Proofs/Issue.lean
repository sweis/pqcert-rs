import Pqcert.Model.Issue
import Pqcert.Spec.Issue
import Pqcert.Proofs.Verify

/-!
# What `self_sign` and `issue` return
-/

namespace Pqcert

open Spec

variable {P : Primitives}

/-! ## The encoded extensions -/

private def usageExtensions (algorithm : Algorithm) : Usage → List Extension
  | .ca pathLen =>
    [⟨true, .basicConstraints ⟨true, pathLen⟩⟩, ⟨true, .keyUsage [.keyCertSign, .cRLSign]⟩]
  | .endEntity purposes =>
    ⟨true, .keyUsage (leastKeyUsage (.endEntity purposes) algorithm)⟩ ::
      if purposes = [] then []
      else [⟨purposes.contains .timeStamping, .extendedKeyUsage purposes⟩]

private def nameExtensions (subject : Subject) : List Extension :=
  if subject.altNames = [] then []
  else [⟨subject.name.isEmpty, .subjectAltName (subject.altNames.map generalName)⟩]

private def PurposesEncodable (usage : Usage) : Prop :=
  ∀ purposes, usage = .endEntity purposes → purposes.Nodup ∧ .anyExtendedKeyUsage ∉ purposes ∧
    (.timeStamping ∈ purposes → purposes = [.timeStamping])

private theorem encodeUsageExtensions_eq_ok {algorithm : Algorithm} {usage : Usage}
    {exts : List Extension} :
    encodeUsageExtensions algorithm usage = .ok exts ↔
      PurposesEncodable usage ∧ exts = usageExtensions algorithm usage := by
  have alone {purposes : List Oid} :
      (.timeStamping ∉ purposes ∨ purposes.length = 1) ↔
        (.timeStamping ∈ purposes → purposes = [.timeStamping]) := by
    refine ⟨fun h hm => ?_, fun h => Decidable.or_iff_not_imp_left.mpr fun hm => ?_⟩
    · obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp (h.resolve_left (· hm))
      simpa [eq_comm] using hm
    · rw [h (Decidable.not_not.mp hm)]; rfl
  rcases usage with _ | purposes
  · simp [encodeUsageExtensions, usageExtensions, PurposesEncodable, @eq_comm _ exts]
  · by_cases empty : purposes = [] <;> cases algorithm <;>
      simp [encodeUsageExtensions, usageExtensions, PurposesEncodable, leastKeyUsage, empty, alone,
        @eq_comm _ exts, and_assoc]

private theorem toGeneralName_eq_ok {name : AltName} {general : GeneralName} :
    name.toGeneralName = .ok general ↔ IsAscii name ∧ general = generalName name := by
  cases name <;> simp [AltName.toGeneralName, IsAscii, generalName, @eq_comm _ general]

private theorem encodeSubjectExtensions_eq_ok {algorithm : Algorithm} {subject : Subject}
    {usage : Usage} {exts : List Extension} :
    encodeSubjectExtensions algorithm subject usage = .ok exts ↔
      PurposesEncodable usage ∧ (∀ name ∈ subject.altNames, IsAscii name) ∧
        exts = usageExtensions algorithm usage ++ nameExtensions subject := by
  have names {l : List AltName} {out : List GeneralName} :=
    @collect_eq_ok _ _ AltName.toGeneralName generalName
      (fun _ _ h => (toGeneralName_eq_ok.mp h).2) l out
  by_cases empty : subject.altNames = [] <;>
    simp [encodeSubjectExtensions, nameExtensions, encodeUsageExtensions_eq_ok, empty, names,
      toGeneralName_eq_ok, @eq_comm _ exts, and_assoc]

/-! ## `build` -/

private def builtTbs (P : Primitives) (issuer : Option Certificate) (key : PublicKey)
    (t : Template) (serial : Integer) : TbsCertificate where
  version := 2
  serial := serial
  signature := mlDsa87
  issuer := (issuer.map (·.inner.subject)).getD t.subject.name
  notBefore := t.notBefore
  notAfter := t.notAfter
  subject := t.subject.name
  publicKey := key.toSpki
  issuerUniqueId := none
  subjectUniqueId := none
  extensions := usageExtensions key.algorithm t.usage ++ nameExtensions t.subject ++
    keyIdExtensions (P.keyId key.bytes) (authorityKeyIdFor issuer t.usage (P.keyId key.bytes))

private def built (P : Primitives) (issuer : Option Certificate) (key : PublicKey) (t : Template)
    (serial : Integer) (signature : Bytes) : X509 :=
  ⟨builtTbs P issuer key t serial, P.encodeTbs (builtTbs P issuer key t serial), mlDsa87,
    0, signature⟩

variable {signer : PrivateKey} {key : PublicKey} {t : Template} {random : SerialRandomness}
  {cert : Certificate}

private theorem build_eq_ok {issuer : Option Certificate} :
    build P signer issuer key t (randomSerial random) = .ok cert ↔
      t.notAfter < t.notBefore + 180 * 86400 ∧ PurposesEncodable t.usage ∧
      (∀ name ∈ t.subject.altNames, IsAscii name) ∧
      t.notBefore ≤ MAX_TIME ∧ t.notAfter ≤ MAX_TIME ∧ ∃ signature,
        signer.sign P (P.encodeTbs (builtTbs P issuer key t (randomSerial random))) =
          .ok signature ∧
        P.decodeOwn (built P issuer key t (randomSerial random) signature) = .ok () ∧
        Certificate.fromX509 P (built P issuer key t (randomSerial random) signature) =
          .ok cert := by
  have lifetime : ¬(t.notAfter - t.notBefore ≥ MAX_LIFETIME_DAYS * 86400) ↔
      t.notAfter < t.notBefore + 180 * 86400 := by
    unfold MAX_LIFETIME_DAYS; omega
  simp only [build, bind_eq_ok, exists_unit, require_eq_ok, ensure_eq_ok,
    encodeSubjectExtensions_eq_ok, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    lifetime]
  constructor
  · rintro ⟨h₁, _, ⟨h₂, h₃, rfl⟩, h⟩; exact ⟨h₁, h₂, h₃, h⟩
  · rintro ⟨h₁, h₂, h₃, h⟩; exact ⟨h₁, _, ⟨h₂, h₃, rfl⟩, h⟩

section
variable {issuer : Option Certificate} {serial : Integer} {signature : Bytes}

private theorem built_has {critical : Bool} {value : ExtensionValue} :
    (built P issuer key t serial signature).Has critical value ↔
      (∃ pathLen, t.usage = .ca pathLen ∧ critical = true ∧
        value = .basicConstraints ⟨true, pathLen⟩) ∨
      (critical = true ∧ value = .keyUsage (leastKeyUsage t.usage key.algorithm)) ∨
      (∃ purposes, t.usage = .endEntity purposes ∧ purposes ≠ [] ∧
        critical = purposes.contains .timeStamping ∧ value = .extendedKeyUsage purposes) ∨
      (t.subject.altNames ≠ [] ∧ critical = t.subject.name.isEmpty ∧
        value = .subjectAltName (t.subject.altNames.map generalName)) ∨
      (critical = false ∧ value = .subjectKeyId (P.keyId key.bytes)) ∨
      (∃ id, authorityKeyIdFor issuer t.usage (P.keyId key.bytes) = some id ∧ critical = false ∧
        value = .authorityKeyId ⟨some id, none, none⟩) := by
  simp only [X509.Has, built, builtTbs, nameExtensions, keyIdExtensions]
  generalize authorityKeyIdFor _ _ _ = aki
  rcases t.usage with _ | purposes
  · cases aki <;> by_cases t.subject.altNames = [] <;> simp [usageExtensions, leastKeyUsage, *]
  · cases aki <;> by_cases t.subject.altNames = [] <;> by_cases purposes = [] <;>
      simp [usageExtensions, *]

private theorem built_nodup :
    ((built P issuer key t serial signature).extensions.map (·.oid)).Nodup := by
  simp only [built, builtTbs, nameExtensions, keyIdExtensions]
  generalize authorityKeyIdFor _ _ _ = aki
  rcases t.usage with _ | purposes
  · cases aki <;> by_cases t.subject.altNames = [] <;>
      simp [usageExtensions, Extension.oid, ExtensionValue.oid, *] <;> decide
  · cases aki <;> by_cases t.subject.altNames = [] <;> by_cases purposes = [] <;>
      simp [usageExtensions, Extension.oid, ExtensionValue.oid, *] <;> decide

private theorem built_isCa :
    (built P issuer key t serial signature).IsCa ↔ ∃ pathLen, t.usage = .ca pathLen := by
  simp [X509.IsCa, X509.HasValue, built_has]

private theorem built_conventional : (built P issuer key t serial signature).Conventional :=
  ⟨by simp [X509.IsMtcCa, X509.HasValue, built_has], (by decide : Oid.mlDsa87 ≠ .mtcProof)⟩

private theorem built_reflects (encodable : PurposesEncodable t.usage)
    (nonempty : t.usage ≠ .endEntity []) :
    Reflects P t key (built P issuer key t serial signature) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, ?_, built_isCa, ?_, ?_, ?_, ?_, ?_, fun ⟨_, _⟩ hm => ?_, ?_⟩
  · obtain ⟨_ | _, _⟩ := key <;> rfl
  · simp [X509.PathLen, X509.HasValue, built_has]
  · simp [X509.Purposes, X509.HasValue, built_has]; grind
  · simp [X509.KeyUsage, X509.HasValue, built_has]
  · intro names
    cases h : t.subject.altNames <;> simp +contextual [X509.AltNames, X509.HasValue, built_has, h]
  · simp [X509.SubjectKeyId, X509.HasValue, built_has]
  · have := built_has.mp hm; grind [ExtensionValue.oid]
  · simp only [built_has]; grind [PurposesEncodable]

/-- What every generated certificate satisfies, whoever signs it. -/
private theorem build_sound
    (h : build P signer issuer key t (randomSerial random) = .ok cert) :
    cert.Parsed P ∧ Reflects P t key cert.inner ∧ ShortLived cert.inner ∧ ∃ signature,
      cert.inner = built P issuer key t (randomSerial random) signature ∧
      signer.publicKey.algorithm = .mlDsa87 ∧
      P.verify signer.publicKey.bytes cert.inner.tbsDer signature = true := by
  obtain ⟨lifetime, encodable, _, _, _, signature, signed, _, parsed⟩ := build_eq_ok.mp h
  have inner := (Certificate.fromX509_eq_ok.mp parsed).1
  have parsed := Certificate.parsed_of_fromX509 parsed
  obtain ⟨algorithm, _, verifies⟩ := PrivateKey.sign_eq_ok.mp signed
  refine ⟨parsed, inner ▸ built_reflects encodable fun empty => ?_,
    ⟨parsed.localRules.validity, inner ▸ lifetime⟩, signature, inner, algorithm, inner ▸ verifies⟩
  -- With no purposes there is no extendedKeyUsage, so the profile check would have failed.
  obtain ⟨_, purposes, _⟩ := ((parsed.cnsa2 (inner ▸ built_conventional)).endEntity
    (by simp [inner, built_isCa, empty])).purposes
  simp [inner, X509.Purposes, X509.HasValue, built_has, empty] at purposes

end

/-! ## Soundness -/

/-- **A self-signed certificate** conforms to the profile, reflects the template, lasts
at most 180 days, and verifies under its own key. -/
theorem selfSign_sound (h : selfSign P signer t random = .ok cert) :
    cert.Parsed P ∧ cert.inner.Conventional ∧ Cnsa2 True cert.inner ∧
      Reflects P t signer.publicKey cert.inner ∧ ShortLived cert.inner ∧
      SelfSigned P cert.inner ∧ KeyIdsChain cert.inner cert.inner := by
  obtain ⟨parsed, reflects, short, signature, inner, algorithm, verifies⟩ := build_sound h
  have name : cert.inner.issuer = cert.inner.subject := inner ▸ rfl
  have agree : ∀ id, cert.inner.AuthorityKeyIdField id → id = P.keyId signer.publicKey.bytes := by
    simp only [inner, X509.AuthorityKeyIdField, X509.AuthorityKeyId, X509.HasValue, built_has]
    cases t.usage <;> grind [authorityKeyIdFor]
  refine ⟨parsed, inner ▸ built_conventional, parsed.cnsa2_of (inner ▸ built_conventional)
    (fun _ _ => ⟨name, fun id hid => (reflects.subjectKeyId id).mpr (agree id hid)⟩)
    (fun _ other => absurd trivial other), reflects, short, ⟨name, ?_⟩,
    fun a s ha hs => (agree a ha).trans ((reflects.subjectKeyId s).mp hs).symm,
    (absurd rfl ·), ?_, ?_⟩
  · rw [inner] at verifies ⊢
    exact ⟨Algorithm.identifier_eq_mlDsa87.mpr algorithm, rfl, rfl, rfl, verifies⟩
  all_goals simp only [inner, X509.AuthorityKeyId, X509.HasValue, built_has]; grind

theorem Spec.IssuedUnder.issuer_ne_subject {c issuer : X509} (h : IssuedUnder P c issuer) :
    c.issuer ≠ c.subject := by
  intro heq
  simpa [heq, P.namesAreSimilar_refl] using h.notSelfIssued

variable {issuer : Certificate}

private theorem checkIssuer_eq_ok (hissuer : issuer.Parsed P) :
    checkIssuer P signer issuer t = .ok () ↔
      signer.publicKey = issuer.publicKey ∧ issuer.inner.IsCa ∧
      PathLenAllowed t.usage issuer.inner ∧
      P.namesAreSimilar t.subject.name issuer.inner.subject = false := by
  have room : checkUsagePathLen t.usage issuer.extensions.pathLen = .ok () ↔
      PathLenAllowed t.usage issuer.inner := by
    simp only [PathLenAllowed, ← hissuer.decodes.pathLen_iff]
    rcases t.usage with (_ | _) | _ <;> cases issuer.extensions.pathLen <;>
      simp [checkUsagePathLen, checkPathLen, MAX_PATH_LEN] <;> omega
  simp [checkIssuer, room, hissuer.decodes.isCa_iff]

private theorem issue_eq_ok (hissuer : issuer.Parsed P) :
    issue P signer issuer key t random = .ok cert ↔
      ¬issuer.inner.IsMtcCa ∧ checkIssuer P signer issuer t = .ok () ∧
      build P signer (some issuer) key t (randomSerial random) = .ok cert ∧
      (ValidAt issuer.inner cert.inner.notBefore ∧ ValidAt issuer.inner cert.inner.notAfter ∧
        checkMayCertify issuer cert = .ok ()) ∧ checkIssuedBy P [] cert issuer = .ok () := by
  simp only [issue, checkTerms, bind_eq_ok, exists_unit, require_eq_ok, Option.isNone_iff_eq_none,
    hissuer.decodes.not_isMtcCa_iff, checkValidity_iff, pure_eq_ok, Except.ok.injEq]
  grind

/-- **An issued certificate** conforms to the profile, reflects the template, lasts at
most 180 days, lies within the issuer's validity, and verifies under the issuer. -/
theorem issue_sound (hissuer : issuer.Parsed P)
    (h : issue P signer issuer key t random = .ok cert) :
    cert.Parsed P ∧ cert.inner.Conventional ∧ Cnsa2 False cert.inner ∧
      Reflects P t key cert.inner ∧ ShortLived cert.inner ∧
      IssuedUnder P cert.inner issuer.inner := by
  obtain ⟨signs, checked, generated, ⟨starts, ends, may⟩, issued⟩ := (issue_eq_ok hissuer).mp h
  obtain ⟨_, ca, room, different⟩ := (checkIssuer_eq_ok hissuer).mp checked
  obtain ⟨parsed, reflects, short, _, inner, _⟩ := build_sound generated
  obtain ⟨name, keyIds, signed⟩ := (checkIssuedBy_iff parsed hissuer).mp issued
  have conventional : cert.inner.Conventional := inner ▸ built_conventional
  have under : IssuedUnder P cert.inner issuer.inner :=
    ⟨name, signed.signedBy signs, keyIds, ca, signs,
      ((checkMayCertify_iff hissuer parsed).mp may).2, ⟨starts.1, ends.2⟩,
      by rwa [reflects.subject, name], fun isCa => by
        obtain ⟨_, usage⟩ := reflects.isCa.mp isCa
        obtain ⟨n, rfl, below⟩ := room _ usage
        exact ⟨n, (reflects.pathLen n).mpr usage, below⟩⟩
  refine ⟨parsed, conventional, parsed.cnsa2_of conventional (fun _ => False.elim)
    fun isCa _ => ?_, reflects, short, under⟩
  exact ((parsed.cnsa2 conventional).nonSelfSignedCa isCa fun self =>
    under.issuer_ne_subject self.1).authorityKeyId

/-! ## Issue, then verify -/

variable {S : List TrustedSubtree} {now : Nat}

/-- **Self-sign, then verify.** -/
theorem verifyChain_selfSign (h : selfSign P signer t random = .ok cert)
    (valid : ValidAt cert.inner now) : verifyChain P [cert] [cert] now = .ok cert := by
  obtain ⟨parsed, _, _, _, _, self⟩ := selfSign_sound h
  have single : ∀ c ∈ [cert], c.Parsed P := by simpa
  obtain ⟨found, accepted⟩ := verifyChain_complete single single (.head _) (S := []) <| by
    refine ⟨by simp, by simp, by simp, [], .inr rfl,
      ⟨?_, ?_, ?_, ?_, pathLenRespected_nil, ?_, ?_, ?_⟩,
      fun _ => self, valid, (absurd rfl ·), ?_, ?_, ?_⟩ <;> simp [links]
  have mem := (verifyChain_sound single single (sameName := exactMatch) (by simp) accepted).1
  exact List.mem_singleton.mp mem ▸ accepted

private theorem links_concat {anchor last c : X509} {path : List X509}
    (h : (anchor :: path).getLast? = some last) :
    links anchor (path ++ [c]) = links anchor path ++ [(last, c)] := by
  induction path generalizing anchor with
  | nil => cases h; rfl
  | cons d rest ih => exact congrArg ((anchor, d) :: ·) (ih (by simpa using h))

/-- **An issued certificate extends any valid path that ends at its issuer**, provided
the CAs above the issuer leave room for it. `issue` cannot see those CAs, so `room` and
`purposes` are the caller's responsibility. -/
theorem issue_extends_path (hissuer : issuer.Parsed P)
    (h : issue P signer issuer key t random = .ok cert) {anchor : X509} {path : List X509}
    (last : (anchor :: path).getLast? = some issuer.inner)
    (rfc : Rfc5280Path P S exactMatch anchor path now) (own : LocalPathRules P anchor path now)
    (valid : ValidAt cert.inner now) (room : PathLenRespected exactMatch (anchor :: path))
    (purposes : ∀ ca ∈ (anchor :: path).dropLast, AllowsPurposes ca cert.inner) :
    Rfc5280Path P S exactMatch anchor (path ++ [cert.inner]) now ∧
      LocalPathRules P anchor (path ++ [cert.inner]) now := by
  obtain ⟨parsed, _, _, _, _, under⟩ := issue_sound hissuer h
  have split {p : X509 → Prop} {l : List X509} (hl : ∀ c ∈ l.getLast?, c = issuer.inner)
      (above : ∀ c ∈ l.dropLast, p c) (atIssuer : p issuer.inner) : ∀ c ∈ l, p c := by
    rcases List.eq_nil_or_concat l with rfl | ⟨init, c, rfl⟩
    · nofun
    · simp only [List.concat_eq_append, List.dropLast_concat, List.getLast?_concat] at hl above ⊢
      exact List.forall_mem_append.mpr ⟨above, by simpa [hl c rfl]⟩
  have pathLast : ∀ c ∈ path.getLast?, c = issuer.inner := by
    cases path <;> simp_all [eq_comm]
  have anchorIsCa : anchor.IsCa := by
    cases path
    · cases last; exact under.issuerIsCa
    · exact own.anchorIsCa nofun
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, own.anchorSelfSigned, own.anchorValidity,
    fun _ => anchorIsCa, ?_, ?_, ?_⟩ <;>
    simp only [links_concat last, List.dropLast_concat, List.getLast?_concat,
      List.forall_mem_append, List.forall_mem_singleton, Option.mem_def, Option.some.injEq,
      forall_eq']
  · exact ⟨rfc.signatures, .inl ⟨under.issuerSigns, under.signature⟩⟩
  · exact ⟨rfc.validity, valid⟩
  · exact ⟨rfc.names, beq_iff_eq.mpr under.name⟩
  · exact split pathLast rfc.intermediatesAreCas ⟨hissuer.version, under.issuerIsCa⟩
  · exact (pathLenRespected_cons.mp room).2
  · exact split pathLast rfc.keyCertSign fun _ => hissuer.keyCertSign under.issuerIsCa
  · exact ⟨rfc.recognized, parsed.rfc5280.recognized⟩
  · exact ⟨rfc.unconstrained, parsed.localRules.unconstrained⟩
  · exact (pathLenRespected_cons.mp room).1
  · exact ⟨own.keyIds, under.keyIds⟩
  · exact split (by simp [last]) purposes under.purposes

/-- **Issue under a root, then verify.** If the issuer verifies as its own anchor at any
time, the new certificate verifies under it throughout its validity. -/
theorem verifyChain_issue (hissuer : issuer.Parsed P)
    (h : issue P signer issuer key t random = .ok cert) {earlier : Nat}
    (root : verifyChain P [issuer] [issuer] earlier = .ok issuer)
    (valid : ValidAt cert.inner now) : verifyChain P [cert] [issuer] now = .ok issuer := by
  obtain ⟨parsed, _, _, _, _, under⟩ := issue_sound hissuer h
  have anchors : ∀ c ∈ [issuer], c.Parsed P := by simpa
  have chain : ∀ c ∈ [cert], c.Parsed P := by simpa
  obtain ⟨_, _, _, own⟩ :=
    (verifyChain_sound anchors anchors (sameName := exactMatch) (by simp) root).2.path
  have within : ValidAt issuer.inner now :=
    ⟨Nat.le_trans under.validity.1 valid.1, Nat.le_trans valid.2 under.validity.2⟩
  obtain ⟨found, accepted⟩ := verifyChain_complete chain anchors (.head _) (S := []) <| by
    refine ⟨by simp, by simp, by simp, [cert.inner], .inl rfl,
      issue_extends_path hissuer h (path := []) rfl
        ⟨?_, ?_, ?_, ?_, pathLenRespected_nil, ?_, ?_, ?_⟩
        ⟨own.anchorSelfSigned, within, (absurd rfl ·), ?_, ?_, ?_⟩ valid
        (pathLenRespected_cons.mpr ⟨?_, pathLenRespected_nil⟩) ?_⟩ <;> simp [links]
  have mem := (verifyChain_sound chain anchors (sameName := exactMatch) (by simp) accepted).1
  exact List.mem_singleton.mp mem ▸ accepted

/-! ## Completeness -/

private theorem build_complete {issuer : Option Certificate} (issuable : Issuable P t key)
    (signs : SignsCorrectly P signer)
    (issuerName : ∀ name, name = (issuer.map (·.inner.subject)).getD t.subject.name →
      name ≠ [] ∧ P.checkName name = .ok ())
    (selfSignedCa : ∀ serial signature, ClaimsSelfSigned (built P issuer key t serial signature) →
      ∀ n, t.usage ≠ .ca (some n))
    (authority : ∀ serial signature, let c := built P issuer key t serial signature
      ¬(c.IsCa ∧ ClaimsSelfSigned c) → ∃ id,
        authorityKeyIdFor issuer t.usage (P.keyId key.bytes) = some id) :
    SucceedsIfDecodable P
      (Intended P signer ((issuer.map (·.inner.subject)).getD t.subject.name)
        (authorityKeyIdFor issuer t.usage (P.keyId key.bytes) = some ·) t key)
      (build P signer issuer key t (randomSerial random)) := by
  obtain ⟨signature, signed, length, verifies⟩ :=
    signs.2 (P.encodeTbs (builtTbs P issuer key t (randomSerial random)))
  have encodable : PurposesEncodable t.usage := fun purposes h =>
    have ⟨_, nodup, notAny, alone, _⟩ := issuable.endEntity purposes h
    ⟨nodup, notAny, alone⟩
  have reflects : Reflects P t key (built P issuer key t (randomSerial random) signature) :=
    built_reflects encodable fun h => (issuable.endEntity _ h).1 rfl
  have aki := fun h =>
    show ∃ aki, (built P issuer key t (randomSerial random) signature).AuthorityKeyId aki from
      have ⟨id, hid⟩ := authority (randomSerial random) signature h
      ⟨⟨some id, none, none⟩, false, by simp [built_has, hid]⟩
  have keyUsage {must may} (h : leastKeyUsage t.usage key.algorithm = must) :
      KeyUsageIs (built P issuer key t (randomSerial random) signature) must may :=
    ⟨must, by simp [built_has, h], fun _ => id, fun _ => .inl⟩
  have policies : PoliciesAreAsserted (built P issuer key t (randomSerial random) signature) := by
    simp [PoliciesAreAsserted, built_has]
  have dsa := @Algorithm.identifier_eq_mlDsa87 key.algorithm
  have kem := @Algorithm.identifier_eq_mlKem1024 key.algorithm
  have serial : 0 < integerValue (randomSerial random) := by
    have ⟨low, high⟩ := serial_first_octet random.first
    have : random.rest ≠ [] := fun h => by simpa [h] using random.rest_length
    simp [← serial_positive_iff, randomSerial, high, this]
  have base : BaseValues (built P issuer key t (randomSerial random) signature) :=
    ⟨rfl, rfl, ⟨rfl, length⟩, rfl, (Decidable.em (key.algorithm = .mlDsa87)).imp dsa.mpr fun h =>
      kem.mpr (by cases ha : key.algorithm <;> simp_all)⟩
  have octets : (randomSerial random).octets.length = 20 := by
    simp [randomSerial, random.rest_length]
  suffices conforms : let c := built P issuer key t (randomSerial random) signature
      Cnsa2 (ClaimsSelfSigned c) c ∧ Rfc5280Fields P c ∧ LocalRules P c by
    have parses := Certificate.fromX509_isOk_iff.mpr
      ⟨.cnsa2 built_conventional.1 conforms.1, conforms.2⟩
    have ascii := fun name hn => (issuable.altNames name hn).1
    have starts : t.notBefore ≤ MAX_TIME := Nat.le_trans issuable.lifetime.1 issuable.encodable
    have ends : t.notAfter ≤ MAX_TIME := issuable.encodable
    have released := PrivateKey.sign_eq_ok.mpr ⟨signs.1, signed, verifies⟩
    cases decoded : P.decodeOwn (built P issuer key t (randomSerial random) signature)
    · refine .inr ⟨_, _, ⟨reflects, conforms, by simp [X509.HasValue, built_has], signed, octets,
        rfl, by simp [X509.AuthorityKeyId, X509.HasValue, built_has]⟩, decoded, ?_⟩
      have short : ¬MAX_LIFETIME_DAYS * 86400 ≤ t.notAfter - t.notBefore := by
        have := issuable.lifetime
        unfold MAX_LIFETIME_DAYS; omega
      simp only [build, encodeSubjectExtensions_eq_ok.mpr ⟨encodable, ascii, rfl⟩,
        ensure, require, ge_iff_le, short, starts, ends, decide_true, decide_false, Bool.not_false,
        ite_true, ok_bind]
      refine (congrArg (· >>= _) released).trans ?_
      show (P.decodeOwn (built P issuer key t (randomSerial random) signature) >>= _) = _
      rw [decoded, error_bind]
    · exact .inl (parses.imp fun _ h => build_eq_ok.mpr
        ⟨issuable.lifetime.2, encodable, ascii, starts, ends, signature, released, decoded, h⟩)
  refine ⟨⟨built_nodup, base, fun ca => ?_, fun ca self => ?_, fun ca other => ?_, fun ee => ?_⟩,
    ⟨⟨serial, Nat.le_of_eq octets⟩, (issuerName _ rfl).1,
      fun ca => ?_, fun empty => ?_, ⟨rfl, rfl⟩,
      by simp [built_has], by simp +contextual [built_has], by simp [built_has],
      fun _ _ => ⟨_, (reflects.subjectKeyId _).mpr rfl⟩, by simp [X509.HasValue, built_has],
      fun names h => ?_, fun n h => reflects.isCa.mpr ⟨_, (reflects.pathLen n).mp h⟩,
      fun purposes h => (issuable.endEntity _ ((reflects.purposes _).mp h)).1⟩,
    ⟨by simp [X509.HasValue, built_has], issuable.lifetime.1, .inl (issuerName _ rfl).2,
      issuable.name,
      by simp +contextual [X509.AuthorityKeyId, X509.HasValue, built_has], rfl,
      fun h => dsa.mp h ▸ issuable.validKey, fun h => kem.mp h ▸ issuable.validKey,
      by simp [built_has], fun e he => ?_⟩⟩
  · obtain ⟨_, usage⟩ := reflects.isCa.mp ca
    exact dsa.mpr (issuable.ca _ usage).1
  · obtain ⟨_ | n, usage⟩ := reflects.isCa.mp ca
    · exact ⟨⟨_, (reflects.subjectKeyId _).mpr rfl⟩, keyUsage (usage ▸ rfl),
        by simp [built_has, usage]⟩
    · exact absurd usage (selfSignedCa _ _ self n)
  · obtain ⟨pathLen, usage⟩ := reflects.isCa.mp ca
    exact ⟨⟨keyUsage (usage ▸ rfl), ⟨pathLen, by simp [built_has, usage]⟩, policies⟩,
      aki (other ·.2)⟩
  · obtain ⟨purposes, usage⟩ : ∃ purposes, t.usage = .endEntity purposes := by
      cases h : t.usage
      · exact absurd (reflects.isCa.mpr ⟨_, h⟩) ee
      · exact ⟨_, rfl⟩
    obtain ⟨_, _, notAny, _, consistent⟩ := issuable.endEntity _ usage
    exact ⟨⟨fun h => keyUsage (usage ▸ dsa.mp h ▸ rfl),
      fun h => keyUsage (usage ▸ kem.mp h ▸ rfl), ⟨purposes, (reflects.purposes _).mpr usage,
        notAny, fun p hp _ h => (reflects.keyUsage _).mp h ▸ consistent p hp⟩, policies⟩,
      aki (ee ·.1)⟩
  · obtain ⟨_, usage⟩ := reflects.isCa.mp ca
    exact (issuable.ca _ usage).2
  · have empty : t.subject.name = [] := empty
    exact ⟨t.subject.altNames.map generalName, by simp [built_has, empty, issuable.named empty]⟩
  · obtain ⟨nonempty, rfl⟩ := (reflects.altNames names).mp h
    exact ⟨nonempty, List.forall_mem_map.mpr fun name hn => (issuable.altNames name hn).2⟩
  · have mem := reflects.nothingElse e he
    revert mem
    generalize e.oid = oid
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem Spec.SucceedsIfDecodable.mono {issuer : Name} {p q : Bytes → Prop}
    {result : Result Certificate}
    (h : SucceedsIfDecodable P (Intended P signer issuer p t key) result)
    (weaker : ∀ id, p id → q id) :
    SucceedsIfDecodable P (Intended P signer issuer q t key) result :=
  h.imp_right fun ⟨c, e, i, rest⟩ => ⟨c, e, { i with
    authorityKeyId := fun aki ha => (i.authorityKeyId aki ha).imp fun _ => .imp_left (weaker _) },
    rest⟩

/-- **`self_sign` succeeds** on every issuable template with a subject name and no
pathLenConstraint, given that signing is correct. -/
theorem selfSign_complete (issuable : Issuable P t signer.publicKey)
    (signs : SignsCorrectly P signer) (named : t.subject.name ≠ [])
    (noPathLen : ∀ n, t.usage ≠ .ca (some n)) :
    SucceedsIfDecodable P
      (Intended P signer t.subject.name (· = P.keyId signer.publicKey.bytes) t signer.publicKey)
      (selfSign P signer t random) := by
  refine (build_complete (issuer := none) issuable signs (fun _ h => h ▸ ⟨named, issuable.name⟩)
    (fun _ _ _ => noPathLen) fun _ _ h => ?_).mono
    (by cases t.usage <;> simp +contextual [authorityKeyIdFor, eq_comm])
  cases usage : t.usage
  · refine absurd ⟨built_isCa.mpr ⟨_, usage⟩, rfl, ?_⟩ h
    simp [X509.AuthorityKeyIdField, X509.AuthorityKeyId, X509.HasValue, built_has, usage,
      authorityKeyIdFor]
  · exact ⟨_, rfl⟩

/-- **`issue` succeeds** on every issuable template that the issuer permits, given that
signing is correct. -/
theorem issue_complete (hissuer : issuer.Parsed P) (issuable : Issuable P t key)
    (signs : SignsCorrectly P signer) (keyMatches : signer.publicKey = issuer.publicKey)
    (ca : issuer.inner.IsCa) (notMtcCa : ¬issuer.inner.IsMtcCa)
    (room : PathLenAllowed t.usage issuer.inner)
    (different : P.namesAreSimilar t.subject.name issuer.inner.subject = false)
    (within : issuer.inner.notBefore ≤ t.notBefore ∧ t.notAfter ≤ issuer.inner.notAfter)
    (allowed : ∀ allowed purposes, issuer.inner.Purposes allowed → t.usage = .endEntity purposes →
      .anyExtendedKeyUsage ∈ allowed ∨ ∀ p ∈ purposes, p ∈ allowed) :
    SucceedsIfDecodable P (Intended P signer issuer.inner.subject issuer.inner.SubjectKeyId t key)
      (issue P signer issuer key t random) := by
  obtain ⟨id, hid⟩ := hissuer.rfc5280.caSubjectKeyId ca notMtcCa
  have checked := (checkIssuer_eq_ok hissuer).mpr ⟨keyMatches, ca, room, different⟩
  have aki : authorityKeyIdFor (some issuer) t.usage (P.keyId key.bytes) = some id :=
    hissuer.decodes.subjectKeyId_iff.mpr hid
  have distinct : issuer.inner.subject ≠ t.subject.name := fun heq => by
    simp [heq, P.namesAreSimilar_refl] at different
  obtain ⟨cert, generated⟩ | ⟨c, error, intended, decoded, generated⟩ :=
    (build_complete (random := random) (issuer := some issuer) issuable signs
      (fun _ h => h ▸ ⟨hissuer.rfc5280.caSubject ca, hissuer.localRules.subjectName⟩)
      (fun _ _ self => absurd self.1 distinct) fun _ _ _ => ⟨id, aki⟩).mono
      fun _ => hissuer.decodes.subjectKeyId_iff.mp
  case inr =>
    refine .inr ⟨c, error, intended, decoded, ?_⟩
    simp [issue, require, hissuer.decodes.not_isMtcCa_iff.mpr notMtcCa, checked, generated]
  obtain ⟨parsed, reflects, _, signature, inner, algorithm, verifies⟩ := build_sound generated
  have only {a} : cert.inner.AuthorityKeyId a ↔ a = ⟨some id, none, none⟩ := by
    simp [inner, X509.AuthorityKeyId, X509.HasValue, built_has, aki]
  have lifetime := issuable.lifetime.1
  refine .inl ⟨cert, (issue_eq_ok hissuer).mpr ⟨notMtcCa, checked, generated,
    ⟨?_, ?_, (checkMayCertify_iff hissuer parsed).mpr ⟨ca, fun list h => ?_⟩⟩,
    (checkIssuedBy_iff parsed hissuer).mpr
      ⟨inner ▸ rfl, ⟨?_, fun _ _ => ?_, ?_, ?_⟩, .inl ⟨notMtcCa, ?_⟩⟩⟩⟩
  · rw [ValidAt, reflects.validity.1]; omega
  · rw [ValidAt, reflects.validity.2]; omega
  · refine Classical.or_iff_not_imp_left.mpr fun notAny => ⟨fun purposes hp =>
      (allowed list purposes h ((reflects.purposes _).mp hp)).resolve_left notAny,
      fun none bits hbits => ?_⟩
    cases usage : t.usage
    · simp [(reflects.keyUsage bits).mp hbits, usage, leastKeyUsage]
    · exact absurd ((reflects.purposes _).mpr usage) (none _)
  · rintro a s ⟨_, ha, hfield⟩ ⟨_, hs⟩
    obtain ⟨_, hid⟩ := hid
    cases only.mp ha
    cases hfield
    exact (hissuer.decodes.subjectKeyId.unique hid hs).2
  · exact ⟨⟨id, _, only.mpr rfl, rfl⟩, id, hid⟩
  · simp +contextual [only]
  · simp +contextual [only]
  · have spki := hissuer.spki
    rw [keyMatches] at algorithm verifies
    refine ⟨spki ▸ Algorithm.identifier_eq_mlDsa87.mpr algorithm, spki ▸ rfl, inner ▸ rfl,
      inner ▸ rfl, ?_⟩
    rw [inner] at verifies ⊢
    rwa [spki]

end Pqcert
