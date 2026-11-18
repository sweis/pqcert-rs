import Lean
import Pqcert

/-!
# Audit

Fails if any declaration in `Pqcert/` depends on an axiom beyond Lean's three standard
ones. That rules out `sorry`, added axioms, and proofs that trust compiled code
(`native_decide`, `bv_decide`). It also fails if a definition's compiled code is not the
proved definition, if `Pqcert.lean` misses a file, if a file imports anything outside
`Pqcert/`, or if a headline theorem is missing.
-/

open Lean Elab Command

elab "#audit_library" : command => do
  let env ← getEnv
  let root := (System.FilePath.mk (← getFileName)).withFileName "Pqcert"
  for file in ← root.walkDir do
    unless file.extension == some "lean" do continue
    let parts := (file.withExtension "").components.drop (root.components.length - 1)
    let module := parts.foldl Name.mkStr .anonymous
    unless env.header.moduleNames.contains module do throwError "{module} is not imported"
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless (`Pqcert).isPrefixOf module do continue
    for i in data.imports do
      unless i.module == `Init || (`Pqcert).isPrefixOf i.module do
        throwError "{module} imports {i.module}"
  let mut count := 0
  for (name, info) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`Pqcert).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    count := count + 1
    for ax in ← liftCoreM <| collectAxioms name do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{name} depends on the axiom {ax}"
    if info matches .opaqueInfo _ || info.isUnsafe || isExtern env name ||
        (Compiler.getImplementedBy? env name).isSome || hasInitAttr env name ||
        isIOUnitInitFn env name then
      throwError "{name} does not run its own definition"
  if count == 0 then throwError "no declarations found"

elab "#assert_theorems " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverload id
    unless (← getConstInfo name).isTheorem do throwErrorAt id "{name} is not a theorem"

#audit_library

open Pqcert

#assert_theorems
  -- Profile
  Certificate.fromX509_isOk_iff
  Certificate.Parsed.isCnsa2_iff
  Certificate.Parsed.cnsa2
  -- Path validation
  verifyChain_sound
  verifyChain_complete
  path_nodup
  issuers_are_cas
  anchor_conforms
  path_has_no_mtcCa
  conventional_path
  path_conforms
  -- Issuance
  selfSign_sound
  issue_sound
  selfSign_complete
  issue_complete
  verifyChain_selfSign
  verifyChain_issue
  issue_extends_path
  -- Requests
  Request.fromCertReq_eq_ok_iff
