import Pqcert.Model.Verify
import Pqcert.Proofs.Profile

/-!
# `verify_chain` accepts exactly the specified chains
-/

namespace Pqcert

open Spec

variable {P : Primitives} {S : List TrustedSubtree} {now : Nat}

/-! ## The checks on one certificate or one link -/

@[simp] theorem checkValidity_iff {cert : Certificate} :
    checkValidity cert now = .ok () ↔ ValidAt cert.inner now := by
  simp [checkValidity, ValidAt]

theorem checkMayCertify_iff {ca target : Certificate} (hca : ca.Parsed P)
    (htarget : target.Parsed P) :
    checkMayCertify ca target = .ok () ↔
      ca.inner.IsCa ∧ AllowsPurposes ca.inner target.inner := by
  have effective {allowed : List Oid} (notAny : .anyExtendedKeyUsage ∉ allowed) :
      (∀ p ∈ effectivePurposes target, p ∈ allowed) ↔
        (∀ purposes, target.inner.Purposes purposes → ∀ p ∈ purposes, p ∈ allowed) ∧
        ((∀ purposes, ¬target.inner.Purposes purposes) → ∀ bits, target.inner.KeyUsage bits →
          .digitalSignature ∉ bits ∧ .nonRepudiation ∉ bits) := by
    have usage {bits} : target.inner.KeyUsage bits ↔
        target.extensions.keyUsage.map (·.value) = some bits := htarget.decodes.keyUsage.value.symm
    simp only [effectivePurposes, ← htarget.decodes.purposes_iff, usage]
    cases target.extensions.purposes <;> cases target.extensions.keyUsage <;> simp [notAny]
  simp only [checkMayCertify, bind_eq_ok, exists_unit, require_eq_ok, ifSome_eq_ok,
    hca.decodes.isCa_iff, AllowsPurposes, ← hca.decodes.purposes_iff, Bool.or_eq_true,
    List.contains_eq_mem, decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun _ => forall_congr' fun allowed => imp_congr_right fun _ => ?_
  by_cases any : .anyExtendedKeyUsage ∈ allowed
  · simp [any]
  · rw [effective any]

theorem checkIssuedBy_iff {cert issuer : Certificate} (hcert : cert.Parsed P)
    (hissuer : issuer.Parsed P) :
    checkIssuedBy P S cert issuer = .ok () ↔
      cert.inner.issuer = issuer.inner.subject ∧ KeyIdsChain cert.inner issuer.inner ∧
        Authenticates P S issuer.inner cert.inner := by
  have ids : keyIdsMatch cert issuer = true ↔
      (∀ a s, cert.inner.AuthorityKeyIdField a → issuer.inner.SubjectKeyId s → a = s) ∧
      (cert.inner ≠ issuer.inner → ¬cert.inner.HasProof →
        (∃ a, cert.inner.AuthorityKeyIdField a) ∧ ∃ s, issuer.inner.SubjectKeyId s) := by
    simp only [keyIdsMatch, ← hcert.decodes.authorityKeyId_iff, ← hissuer.decodes.subjectKeyId_iff,
      ← hcert.hasMtcProof_iff]
    cases cert.extensions.authorityKeyIdBytes <;> cases issuer.extensions.subjectKeyIdBytes <;>
      simp [Decidable.or_iff_not_imp_left]
  have pins : authorityCertMatches cert issuer = true ↔
      ∀ aki, cert.inner.AuthorityKeyId aki →
        (∀ serial, aki.certSerial = some serial → serial = issuer.inner.serial) ∧
        ∀ names, aki.certIssuer = some names → .directoryName issuer.inner.issuer ∈ names := by
    have present {aki} : cert.inner.AuthorityKeyId aki ↔
        cert.extensions.authorityKeyId.map (·.value) = some aki :=
      hcert.decodes.authorityKeyId.value.symm
    simp only [authorityCertMatches, present]
    cases cert.extensions.authorityKeyId <;> simp [Option.all_eq_true]
  have signature : verifyEnvelope P cert.inner.tbsDer cert.inner.signatureAlgorithm
      cert.inner.signatureValue issuer.publicKey = .ok () ↔ SignedBy P cert.inner issuer.inner := by
    have spki := hissuer.spki
    rw [verifyEnvelope_eq_ok]
    constructor
    · rintro ⟨alg, whole, key, verifies⟩
      exact ⟨by simpa [spki, PublicKey.toSpki], by rw [spki]; rfl, alg, whole, by rwa [spki]⟩
    · rintro ⟨key, _, alg, whole, verifies⟩
      rw [spki] at key verifies
      exact ⟨alg, whole, Algorithm.identifier_eq_mlDsa87.mp key, verifies⟩
  have authenticated : (if issuer.extensions.mtcCa.isSome then verifyProof P S cert issuer
      else verifyEnvelope P cert.inner.tbsDer cert.inner.signatureAlgorithm
        cert.inner.signatureValue issuer.publicKey) = .ok () ↔
      Authenticates P S issuer.inner cert.inner := by
    simp only [Authenticates, ← signature, ← hissuer.decodes.isMtcCa_iff, ← hcert.hasMtcProof_iff]
    cases issuer.extensions.mtcCa <;> simp [verifyProof]
  simp only [checkIssuedBy, bind_eq_ok, exists_unit, require_eq_ok, beq_iff_eq, ids, pins,
    authenticated]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨agree, present⟩, pins, signed⟩
    exact ⟨⟨agree, present, fun _ _ h => (pins _ h).1 _, fun _ _ h => (pins _ h).2 _⟩, signed⟩
  · rintro ⟨ids, signed⟩
    exact ⟨⟨ids.agree, ids.present⟩, fun _ h => ⟨fun _ => ids.serial _ _ h,
      fun _ => ids.name _ _ h⟩, signed⟩

theorem Spec.Authenticates.signedBy {issuer c : X509} (h : Authenticates P S issuer c)
    (notMtcCa : ¬issuer.IsMtcCa) : SignedBy P c issuer :=
  h.elim (·.2) fun h => absurd h.1 notMtcCa

theorem checkAnchor_iff {anchor : Certificate} (h : anchor.Parsed P) :
    checkAnchor P S anchor = .ok () ↔ (¬anchor.inner.IsMtcCa →
      SelfSigned P anchor.inner ∧ KeyIdsChain anchor.inner anchor.inner) := by
  unfold checkAnchor
  split
  · have notMtcCa := h.decodes.not_isMtcCa_iff.mp (Option.isNone_iff_eq_none.mp ‹_›)
    simp only [bind_eq_ok, exists_unit, require_eq_ok, beq_iff_eq, checkIssuedBy_iff h h]
    exact ⟨fun ⟨name, _, ids, auth⟩ _ => ⟨⟨name, auth.signedBy notMtcCa⟩, ids⟩,
      fun hs => have ⟨⟨name, signed⟩, ids⟩ := hs notMtcCa
        ⟨name, name, ids, .inl ⟨notMtcCa, signed⟩⟩⟩
  · simp_all [← h.decodes.not_isMtcCa_iff]

/-! ## Path length -/

theorem pathLenRespected_nil {sameName : Name → Name → Bool} : PathLenRespected sameName [] := by
  intro above c below h
  cases above <;> cases h

theorem pathLenRespected_cons {sameName : Name → Name → Bool} {c : X509} {rest : List X509} :
    PathLenRespected sameName (c :: rest) ↔
      (∀ n, c.PathLen n → rest.countP (fun d => !sameName d.issuer d.subject) ≤ n) ∧
        PathLenRespected sameName rest := by
  constructor
  · exact fun h => ⟨h [] c rest rfl, fun above d below heq => h (c :: above) d below (heq ▸ rfl)⟩
  · rintro ⟨head, tail⟩ above d below heq
    cases above <;> cases heq
    · exact head
    · exact tail _ d below rfl

/-- The counter survives this certificate and still covers `k` more exactly when both
the inherited limit and this certificate's own limit allow it. -/
theorem updatePathLen_iff {maxPathLen : Option Nat} {cert : Certificate} {k : Nat} :
    (∃ next, updatePathLen maxPathLen cert = .ok next ∧ ∀ n, next = some n → k ≤ n) ↔
      (∀ n, maxPathLen = some n →
        k + (if !exactMatch cert.inner.issuer cert.inner.subject then 1 else 0) ≤ n) ∧
      ∀ n, cert.extensions.pathLen = some n → k ≤ n := by
  unfold updatePathLen
  by_cases selfIssued : cert.inner.issuer = cert.inner.subject <;>
    rcases maxPathLen with _ | _ | m <;> cases cert.extensions.pathLen <;>
    simp [selfIssued, Nat.le_min] <;> omega

/-! ## The loop -/

/-- What `check_issued_by` establishes for an `(issuer, issued)` pair. -/
private def Linked (P : Primitives) (S : List TrustedSubtree) (link : X509 × X509) : Prop :=
  link.2.issuer = link.1.subject ∧ KeyIdsChain link.2 link.1 ∧ Authenticates P S link.1 link.2

private theorem verifyBelow_iff {target issuer : Certificate} {maxPathLen : Option Nat}
    {certs : List Certificate} (htarget : target.Parsed P) (hissuer : issuer.Parsed P)
    (hcerts : ∀ c ∈ certs, c.Parsed P) :
    verifyBelow P S target now issuer maxPathLen certs = .ok () ↔
      (∀ link ∈ links issuer.inner (certs.map (·.inner) ++ [target.inner]), Linked P S link) ∧
      (∀ c ∈ certs.map (·.inner) ++ [target.inner], ValidAt c now) ∧
      (∀ c ∈ certs.map (·.inner), c.IsCa ∧ AllowsPurposes c target.inner) ∧
      PathLenRespected exactMatch (certs.map (·.inner)) ∧
      ∀ n, maxPathLen = some n →
        (certs.map (·.inner)).countP (fun d => !exactMatch d.issuer d.subject) ≤ n := by
  induction certs generalizing issuer maxPathLen with
  | nil =>
    simp [verifyBelow, checkIssuedBy_iff htarget hissuer, links, Linked, pathLenRespected_nil]
  | cons cert rest ih =>
    have hcert := hcerts cert (.head _)
    have update := @updatePathLen_iff maxPathLen cert
      ((rest.map (·.inner)).countP fun d => !exactMatch d.issuer d.subject)
    simp only [verifyBelow, bind_eq_ok, exists_unit, checkIssuedBy_iff hcert hissuer,
      checkValidity_iff, checkMayCertify_iff hcert htarget,
      ih hcert fun c hc => hcerts c (.tail _ hc), links, List.map_cons, List.cons_append,
      List.zip_cons_cons, List.forall_mem_cons, pathLenRespected_cons, List.countP_cons,
      ← hcert.decodes.pathLen_iff]
    constructor
    · rintro ⟨link, valid, may, next, hnext, links, valids, mays, respected, budget⟩
      obtain ⟨inherited, own⟩ := update.mp ⟨next, hnext, budget⟩
      exact ⟨⟨link, links⟩, ⟨valid, valids⟩, ⟨may, mays⟩, ⟨own, respected⟩, inherited⟩
    · rintro ⟨⟨link, links⟩, ⟨valid, valids⟩, ⟨may, mays⟩, ⟨own, respected⟩, inherited⟩
      obtain ⟨next, hnext, budget⟩ := update.mpr ⟨inherited, own⟩
      exact ⟨link, valid, may, next, hnext, links, valids, mays, respected, budget⟩

theorem verifyPath_iff {path : List Certificate} {anchor : Certificate}
    (hpath : ∀ c ∈ path, c.Parsed P) (hanchor : anchor.Parsed P) :
    verifyPath P S path anchor now = .ok () ↔
      Rfc5280Path P S exactMatch anchor.inner (path.map (·.inner)).reverse now ∧
        LocalPathRules P anchor.inner (path.map (·.inner)).reverse now := by
  simp only [verifyPath, bind_eq_ok, exists_unit, checkAnchor_iff hanchor, checkValidity_iff]
  cases path with
  | nil =>
    constructor
    · rintro ⟨self, valid, _⟩
      refine ⟨⟨?_, ?_, ?_, ?_, pathLenRespected_nil, ?_, ?_, ?_⟩,
        self, valid, (absurd rfl ·), ?_, ?_, ?_⟩ <;> simp [links]
    · exact fun ⟨_, own⟩ => ⟨own.anchorSelfSigned, own.anchorValidity, rfl⟩
  | cons target intermediates =>
    have htarget := hpath target (.head _)
    have hrest : ∀ c ∈ intermediates.reverse, c.Parsed P :=
      fun c hc => hpath c (.tail _ (List.mem_reverse.mp hc))
    have inner {p : X509 → Prop} (h : ∀ c : Certificate, c.Parsed P → p c.inner) :
        ∀ c ∈ intermediates.reverse.map (·.inner) ++ [target.inner], p c := by
      simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]
      exact ⟨fun c hc => h c (hrest c hc), h _ htarget⟩
    simp only [bind_eq_ok, exists_unit, checkMayCertify_iff hanchor htarget,
      verifyBelow_iff htarget hanchor hrest, List.map_cons, List.reverse_cons, ← List.map_reverse,
      hanchor.decodes.pathLen_iff]
    constructor
    · rintro ⟨self, valid, ⟨ca, allows⟩, linked, valids, mays, respected, budget⟩
      refine ⟨⟨fun l hl => (linked l hl).2.2, valids, fun l hl => beq_iff_eq.mpr (linked l hl).1,
        ?_, ?_, ?_, inner fun _ h => h.rfc5280.recognized,
        inner fun _ h => h.localRules.unconstrained⟩,
        self, valid, fun _ => ca, ?_, fun l hl => (linked l hl).2.1, ?_⟩ <;>
        rw [List.dropLast_concat]
      · exact fun c hc => ⟨inner (p := (·.version = 2)) (fun _ h => h.version) c
          (List.mem_append_left _ hc), (mays c hc).1⟩
      · exact respected
      · exact fun c hc => inner (p := fun c => c.IsCa → ∀ bits, c.KeyUsage bits → _ ∈ bits)
          (fun _ h ca _ => h.keyCertSign ca) c (List.mem_append_left _ hc) (mays c hc).1
      · exact budget
      · simpa using ⟨allows, fun c hc => (mays _ (by simpa using ⟨c, hc, rfl⟩)).2⟩
    · rintro ⟨rfc, own⟩
      have allows := own.purposes target.inner (by simp)
      have cas := rfc.intermediatesAreCas
      have respected := rfc.pathLen
      have budget := own.anchorPathLen
      rw [List.dropLast_concat] at allows cas respected budget
      exact ⟨own.anchorSelfSigned, own.anchorValidity,
        ⟨own.anchorIsCa (by simp), allows _ (.head _)⟩,
        fun l hl => ⟨beq_iff_eq.mp (rfc.names l hl), own.keyIds l hl, rfc.signatures l hl⟩,
        rfc.validity, fun c hc => ⟨(cas c hc).2, allows c (.tail _ hc)⟩, respected, budget⟩

/-! ## Choosing an anchor -/

/-- What the loop in `verify_chain` tests for one anchor. -/
private def Accepts (P : Primitives) (S : List TrustedSubtree) (chain : List Certificate)
    (last : Certificate) (now : Nat) (anchor : Certificate) : Prop :=
  (anchor.inner.subject == last.inner.issuer ||
      (last.extensions.mtcCa.isSome && anchor.inner == last.inner)) = true ∧
    verifyPath P S (if anchor.inner == last.inner then chain.dropLast else chain) anchor now =
      .ok ()

private theorem tryAnchors_sound {chain anchors : List Certificate} {last anchor : Certificate}
    {error : Error} (h : tryAnchors P S chain last now error anchors = .ok anchor) :
    anchor ∈ anchors ∧ Accepts P S chain last now anchor := by
  induction anchors generalizing error with
  | nil => cases h
  | cons a rest ih =>
    simp only [tryAnchors] at h
    split at h
    · split at h
      · cases h
        exact ⟨.head _, ‹_›, ‹_›⟩
      · exact (ih h).imp_left (.tail _)
    · exact (ih h).imp_left (.tail _)

private theorem tryAnchors_complete {chain anchors : List Certificate} {last anchor : Certificate}
    {error : Error} (mem : anchor ∈ anchors) (accepts : Accepts P S chain last now anchor) :
    ∃ found, tryAnchors P S chain last now error anchors = .ok found := by
  induction anchors generalizing error with
  | nil => cases mem
  | cons a rest ih =>
    simp only [tryAnchors]
    cases mem with
    | head => simp only [accepts.1, accepts.2, ite_true]; exact ⟨_, rfl⟩
    | tail _ mem =>
      split
      · split
        · exact ⟨_, rfl⟩
        · exact ih mem
      · exact ih mem

/-- A copy of the anchor at the top of a path can be removed. -/
private theorem drop_anchor {sameName : Name → Name → Bool} {anchor : X509} {path : List X509}
    (rfc : Rfc5280Path P S sameName anchor (anchor :: path) now)
    (own : LocalPathRules P anchor (anchor :: path) now) :
    Rfc5280Path P S sameName anchor path now ∧ LocalPathRules P anchor path now := by
  have sub : ∀ c ∈ path.dropLast, c ∈ (anchor :: path).dropLast := by
    cases path <;> simp +contextual
  refine ⟨⟨fun l hl => rfc.signatures l (.tail _ hl), fun c hc => rfc.validity c (.tail _ hc),
    fun l hl => rfc.names l (.tail _ hl), fun c hc => rfc.intermediatesAreCas c (sub c hc), ?_,
    fun c hc => rfc.keyCertSign c (sub c hc), fun c hc => rfc.recognized c (.tail _ hc),
    fun c hc => rfc.unconstrained c (.tail _ hc)⟩, own.anchorSelfSigned, own.anchorValidity,
    fun _ => own.anchorIsCa nofun, fun n hn => ?_, fun l hl => own.keyIds l (.tail _ hl), ?_⟩
  · cases path
    · exact pathLenRespected_nil
    · exact (pathLenRespected_cons.mp rfc.pathLen).2
  · cases path
    · exact Nat.zero_le _
    · exact Nat.le_trans (List.Sublist.countP_le (List.sublist_cons_self _ _))
        (own.anchorPathLen n hn)
  · cases path
    · nofun
    · exact fun target ht ca hca => own.purposes target (by simpa using ht) ca (.tail _ hca)

private theorem accepts_iff {chain : List Certificate} {last anchor : Certificate}
    (hchain : ∀ c ∈ chain, c.Parsed P) (hanchor : anchor.Parsed P)
    (hlast : chain.getLast? = some last) :
    Accepts P S chain last now anchor ↔
      ∃ path, Presents (chain.map (·.inner)) anchor.inner path ∧
        Rfc5280Path P S exactMatch anchor.inner path now ∧
        LocalPathRules P anchor.inner path now := by
  obtain ⟨below, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  have hbelow : ∀ c ∈ below, c.Parsed P := fun c hc => hchain c (List.mem_append_left _ hc)
  have reverse : ((below ++ [last]).map (·.inner)).reverse =
      last.inner :: (below.map (·.inner)).reverse := by simp
  have hlast := hchain last (by simp)
  simp only [Accepts, Presents, List.dropLast_concat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    reverse, hlast.decodes.isMtcCa_iff]
  by_cases same : anchor.inner = last.inner
  · rw [ite_eq_left same, verifyPath_iff hbelow hanchor, ← same]
    have candidate {path} (own : LocalPathRules P anchor.inner path now) :
        anchor.inner.subject = anchor.inner.issuer ∨
          anchor.inner.IsMtcCa ∧ anchor.inner = anchor.inner :=
      (Classical.em _).elim (fun mtc => .inr ⟨mtc, rfl⟩)
        fun notMtcCa => .inl (own.anchorSelfSigned notMtcCa).1.1.symm
    constructor
    · exact fun ⟨_, valid⟩ => ⟨_, .inr rfl, valid⟩
    · rintro ⟨_, rfl | heq, rfc, own⟩
      · exact ⟨candidate own, drop_anchor rfc own⟩
      · cases heq
        exact ⟨candidate own, rfc, own⟩
  · rw [ite_eq_right same, verifyPath_iff hchain hanchor, reverse]
    constructor
    · exact fun ⟨_, valid⟩ => ⟨_, .inl rfl, valid⟩
    · rintro ⟨_, rfl | heq, rfc, own⟩
      · exact ⟨.inl (beq_iff_eq.mp (rfc.names _ (.head _))).symm, rfc, own⟩
      · exact absurd (List.cons.inj heq).1.symm same

/-- A coarser name comparison matches more links and counts fewer intermediates. -/
theorem Spec.Rfc5280Path.mono {sameName : Name → Name → Bool}
    (refl : ∀ name, sameName name name = true) {anchor : X509} {path : List X509}
    (h : Rfc5280Path P S exactMatch anchor path now) :
    Rfc5280Path P S sameName anchor path now := by
  have coarser {a b : Name} (hab : exactMatch a b = true) : sameName a b = true :=
    beq_iff_eq.mp hab ▸ refl a
  refine { h with
    names := fun l hl => coarser (h.names l hl)
    pathLen := fun above c below heq n hn =>
      Nat.le_trans (List.countP_mono_left fun d _ hd => ?_) (h.pathLen above c below heq n hn) }
  cases hexact : exactMatch d.issuer d.subject
  · rfl
  · simp [coarser hexact] at hd

/-! ## Headline theorems -/

section
variable {chain anchors : List Certificate} {anchor : Certificate}
  (hchain : ∀ c ∈ chain, c.Parsed P) (hanchors : ∀ a ∈ anchors, a.Parsed P)
include hchain hanchors

/-- **Soundness.** An accepted chain presents a valid path from the returned anchor,
which is one of the trusted ones, with every proof checked against the caller's subtrees
`S`. This holds for every reflexive name comparison, and so for the one in RFC 5280
section 7.1. -/
theorem verifyChain_sound {sameName : Name → Name → Bool}
    (refl : ∀ name, sameName name name = true)
    (h : verifyChainWithSubtrees P S chain anchors now = .ok anchor) :
    anchor ∈ anchors ∧ ValidChain P S sameName (chain.map (·.inner)) anchor.inner now := by
  simp only [verifyChainWithSubtrees, bind_eq_ok, okOr_eq_ok, exists_unit, require_eq_ok,
    decide_eq_true_eq, allDistinct_iff] at h
  obtain ⟨last, hlast, bounded, distinct, h⟩ := h
  obtain ⟨mem, accepts⟩ := tryAnchors_sound h
  obtain ⟨path, presents, rfc, own⟩ := (accepts_iff hchain (hanchors _ mem) hlast).mp accepts
  refine ⟨mem, ?_, by simpa [MAX_CHAIN_LEN] using bounded, distinct, path, presents,
    rfc.mono refl, own⟩
  rintro heq
  rw [List.map_eq_nil_iff.mp heq] at hlast
  cases hlast

/-- **Completeness.** A chain that is valid for some trusted anchor, comparing names
exactly, is accepted. -/
theorem verifyChain_complete (mem : anchor ∈ anchors)
    (valid : ValidChain P S exactMatch (chain.map (·.inner)) anchor.inner now) :
    ∃ found, verifyChainWithSubtrees P S chain anchors now = .ok found := by
  obtain ⟨last, hlast⟩ : ∃ last, chain.getLast? = some last := by
    cases chain
    · exact absurd rfl valid.nonempty
    · exact ⟨_, List.getLast?_cons⟩
  have bounded : chain.length ≤ MAX_CHAIN_LEN := by simpa [MAX_CHAIN_LEN] using valid.bounded
  simpa [verifyChainWithSubtrees, hlast, bounded, valid.distinct] using
    tryAnchors_complete mem ((accepts_iff hchain (hanchors _ mem) hlast).mpr valid.path)

end

/-! ## Consequences for valid paths -/

section
variable {sameName : Name → Name → Bool} {anchor : X509} {path : List X509}

theorem issuer_mem_of_link {link : X509 × X509} (h : link ∈ links anchor path) :
    link.1 ∈ anchor :: path.dropLast := by
  induction path generalizing anchor with
  | nil => cases h
  | cons c rest ih =>
    cases h with
    | head => exact .head _
    | tail _ h => cases rest <;> first | exact .tail _ (ih h) | cases h

theorem exists_link_of_mem {c : X509} (h : c ∈ path) :
    ∃ issuer, (issuer, c) ∈ links anchor path := by
  induction path generalizing anchor with
  | nil => cases h
  | cons d rest ih =>
    cases h with
    | head => exact ⟨anchor, .head _⟩
    | tail _ h => exact (ih h).imp fun _ => .tail _

/-- **No certificate repeats** in the path that a valid chain presents. -/
theorem path_nodup {chain : List X509} (distinct : chain.Nodup)
    (presents : Presents chain anchor path) : path.Nodup := by
  have := (List.reverse_perm chain).nodup_iff.mpr distinct
  rcases presents with h | h <;> rw [h] at this
  · exact this
  · exact (List.nodup_cons.mp this).2

/-- **Every issuer is a CA**, including the anchor. -/
theorem issuers_are_cas (rfc : Rfc5280Path P S sameName anchor path now)
    (own : LocalPathRules P anchor path now) : ∀ link ∈ links anchor path, link.1.IsCa := by
  intro link hl
  rcases List.mem_cons.mp (issuer_mem_of_link hl) with heq | mem
  · exact heq ▸ own.anchorIsCa (by rintro rfl; cases hl)
  · exact (rfc.intermediatesAreCas _ mem).2

end

theorem Spec.SignedBy.not_hasProof {c issuer : X509} (h : SignedBy P c issuer) : ¬c.HasProof :=
  fun proof => absurd ((congrArg AlgorithmIdentifier.oid h.signatureAlgorithm).symm.trans proof)
    (by decide)

/-- **A Merkle Tree CA can only be the anchor.** -/
theorem path_has_no_mtcCa {sameName : Name → Name → Bool} {anchor : X509} {path : List X509}
    (parsed : ∀ c ∈ path, ∃ cert : Certificate, cert.Parsed P ∧ cert.inner = c)
    (rfc : Rfc5280Path P S sameName anchor path now) : ∀ c ∈ path, ¬c.IsMtcCa := by
  intro c mem isMtcCa
  obtain ⟨cert, h, rfl⟩ := parsed c mem
  obtain ⟨issuer, link⟩ := exists_link_of_mem (anchor := anchor) mem
  have unsigned := (h.mtcAuthority isMtcCa).unsigned.2.1
  rcases rfc.signatures _ link with ⟨_, signed⟩ | ⟨_, proof, _⟩
  · exact absurd (unsigned.symm.trans signed.signatureAlgorithm) (by decide)
  · exact absurd ((congrArg AlgorithmIdentifier.oid unsigned).symm.trans proof) (by decide)

/-- **Under a conventional anchor, every link is an ML-DSA-87 signature** and every
certificate is conventional. -/
theorem conventional_path {sameName : Name → Name → Bool} {anchor : X509} {path : List X509}
    (parsed : ∀ c ∈ path, ∃ cert : Certificate, cert.Parsed P ∧ cert.inner = c)
    (rfc : Rfc5280Path P S sameName anchor path now) (notMtcCa : ¬anchor.IsMtcCa) :
    (∀ link ∈ links anchor path, SignedBy P link.2 link.1) ∧ ∀ c ∈ path, c.Conventional := by
  have signed : ∀ link ∈ links anchor path, SignedBy P link.2 link.1 := fun link hl => by
    refine (rfc.signatures link hl).signedBy ?_
    rcases List.mem_cons.mp (issuer_mem_of_link hl) with heq | mem
    · exact heq ▸ notMtcCa
    · exact path_has_no_mtcCa parsed rfc _ (List.dropLast_subset _ mem)
  refine ⟨signed, fun c mem => ⟨path_has_no_mtcCa parsed rfc c mem, ?_⟩⟩
  obtain ⟨issuer, link⟩ := exists_link_of_mem (anchor := anchor) mem
  exact (signed _ link).not_hasProof

section
variable {cert : Certificate} (h : cert.Parsed P)
include h

/-- Sections 7.1 and 7.2 differ only in authorityKeyIdentifier and pathLenConstraint. -/
theorem Certificate.Parsed.cnsa2_of (conventional : cert.inner.Conventional) {selfSigned : Prop}
    (claims : cert.inner.IsCa → selfSigned → ClaimsSelfSigned cert.inner)
    (authority : cert.inner.IsCa → ¬selfSigned → ∃ aki, cert.inner.AuthorityKeyId aki) :
    Cnsa2 selfSigned cert.inner := by
  have profile := h.cnsa2 conventional
  refine { profile with
    selfSignedCa := fun ca self => profile.selfSignedCa ca (claims ca self)
    nonSelfSignedCa := fun ca other => ?_ }
  by_cases self : ClaimsSelfSigned cert.inner
  · have role := profile.selfSignedCa ca self
    refine ⟨⟨role.keyUsage, ⟨_, role.basicConstraints⟩,
      fun critical oids hm => ⟨?_, (h.rfc5280.policies _ ⟨_, hm⟩).1⟩⟩, authority ca other⟩
    cases critical <;> first | rfl | exact absurd hm (h.localRules.policies _)
  · exact profile.nonSelfSignedCa ca self

/-- **An accepted anchor is a Merkle Tree CA, or is self-signed and meets the CNSA 2.0
profile as such.** -/
theorem anchor_conforms {path : List X509} (own : LocalPathRules P cert.inner path now) :
    MtcAuthority P cert.inner ∨ SelfSigned P cert.inner ∧ Cnsa2 True cert.inner := by
  refine (Classical.em cert.inner.IsMtcCa).imp h.mtcAuthority fun notMtcCa => ?_
  obtain ⟨self, ids⟩ := own.anchorSelfSigned notMtcCa
  refine ⟨self, h.cnsa2_of ⟨notMtcCa, self.2.not_hasProof⟩
    (fun ca _ => ⟨self.1, fun id hid => ?_⟩) fun _ other => absurd trivial other⟩
  obtain ⟨s, hs⟩ := h.rfc5280.caSubjectKeyId ca notMtcCa
  exact ids.agree id s hid hs ▸ hs

/-- **Conventional certificates in an accepted path meet the profile with "self-signed"
read literally.** The exception is a self-signed certificate whose authorityKeyIdentifier
differs from its subjectKeyIdentifier: it may carry a pathLenConstraint. -/
theorem path_conforms {anchor : X509} {path : List X509}
    (rfc : Rfc5280Path P S exactMatch anchor path now) (own : LocalPathRules P anchor path now)
    (mem : cert.inner ∈ path) (conventional : cert.inner.Conventional)
    (claims : SelfSigned P cert.inner → ClaimsSelfSigned cert.inner) :
    Cnsa2 (SelfSigned P cert.inner) cert.inner := by
  refine h.cnsa2_of conventional (fun _ => claims) fun _ other => ?_
  obtain ⟨issuer, link⟩ := exists_link_of_mem (anchor := anchor) mem
  have different : cert.inner ≠ issuer := by
    rintro rfl
    exact other ⟨beq_iff_eq.mp (rfc.names _ link), (rfc.signatures _ link).signedBy conventional.1⟩
  obtain ⟨⟨_, aki, haki, _⟩, _⟩ := (own.keyIds _ link).present different conventional.2
  exact ⟨aki, haki⟩

end

end Pqcert
