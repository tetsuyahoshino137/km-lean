import KM
import Lean

/-!
# Kernel-level checks

Run `lake env lean checks/Audit.lean` after `lake build`.  An error means that a check failed.

1. The final declarations are theorems, and their types are exactly the propositions that the
   README lists, with no extra premise.  `scripts/check_sources.py` compares the list `finals`
   with the table in the README.
2. Every proposition `…Statement` in `KM/PartA` and `KM/PartB` has a theorem with the same name,
   a lower-case first letter and the suffix `_proved`.  The type of the theorem is the proposition
   applied to its own parameters, quantified in the same order, with no extra premise.
3. The proof of Theorem 1(a) uses the theorems of all propositions in `KM/PartA`, apart from the
   two corollaries.  The proof of Theorem 1(b) uses the theorems of all propositions in
   `KM/PartB`, apart from the corollary on mixed action profiles and those in the list `unusedB`,
   and the general theorems of `KM/PartA` in the list `sharedAB`.  A proof uses a theorem if the theorem occurs in the proof or in a
   declaration of the project that the proof uses.
4. The proof of Theorem 1(a) uses nothing from `KM/PartB` and nothing about Theorem 1(b).  The
   proof of Theorem 1(b) uses neither the elaboration of part (a) nor Theorem 1(a).
5. The declarations of the project depend on no axiom besides `propext`, `Classical.choice` and
   `Quot.sound`.  None of them is an axiom, opaque, unsafe, partial, `implemented_by` or `extern`.
6. The functions used in checks 1 to 5 detect violations that are planted on purpose.
-/

open Lean Elab Command Meta

namespace KM.Audit

def theoremA : Name := `KM.PartA.mainTheoremAStatement_proved
def theoremB : Name := `KM.PartB.mainTheoremStatement_proved

/-- The propositions and the theorems of the table in the README. -/
def finals : List (Name × Name) := [
  (`KM.PartA.MainTheoremAStatement, `KM.PartA.mainTheoremAStatement_proved),
  (`KM.V3.MainTheoremStatement, `KM.PartB.mainTheoremStatement_proved),
  (`KM.PartA.FiniteStrictlyRobustUniqueStatement,
    `KM.PartA.finiteStrictlyRobustUniqueStatement_proved),
  (`KM.V3.FiniteRobustDistributionUniqueStatement,
    `KM.PartB.finiteRobustDistributionUniqueStatement_proved),
  (`KM.PartB.FiniteRobustMixedProfileUniqueStatement,
    `KM.PartB.finiteRobustMixedProfileUniqueStatement_proved),
  (`KM.V3.NullStatement, `KM.V3.nullStatement_proved),
  (`KM.PartA.StrictlyRobustUniqueStatement, `KM.PartA.strictlyRobustUniqueStatement_proved),
  (`KM.V3.RobustDistributionUniqueStatement, `KM.PartB.robustDistributionUniqueStatement_proved),
  (`KM.V3.RobustMixedProfileUniqueStatement, `KM.PartB.robustMixedProfileUniqueStatement_proved)]

/-- The two propositions of `KM/PartA` that Theorem 1(a) implies and does not use. -/
def corollariesA : List Name := [
  `KM.PartA.StrictlyRobustUniqueStatement, `KM.PartA.FiniteStrictlyRobustUniqueStatement]

/-- The proposition of `KM/PartB` that Theorem 1(b) implies and does not use. -/
def corollariesB : List Name := [`KM.PartB.FiniteRobustMixedProfileUniqueStatement]

/-- General theorems of `KM/PartA` that the proof of Theorem 1(b) uses.  They concern the grid,
the experiment, `lem:a_decomposition` and `lem:a_averaging`. -/
def sharedAB : List Name := [
  `KM.PartA.gridStatement_proved, `KM.PartA.experimentStatement_proved,
  `KM.PartA.conditionalTypesStatement_proved, `KM.PartA.decompositionStatement_proved,
  `KM.PartA.averagingStatement_proved]

/-- Propositions of `KM/PartB` that are proved but not used.  The proof of Theorem 1(b) uses the
same facts in another form.  `docs/proof-map.md` explains where. -/
def unusedB : List Name := [
  `KM.PartB.ComProfileStatement, `KM.PartB.MainSupportStatement, `KM.PartB.DisjointStatement,
  `KM.PartB.CommitmentLawStatement]

/-- The proof of Theorem 1(b) must not use these: the elaboration of part (a) and Theorem 1(a). -/
def forbiddenB : List Name := [
  `KM.PartA.gameA, `KM.PartA.ValidData, `KM.PartA.perturbed, `KM.PartA.EtaOutcomeDeterminacy,
  `KM.PartA.MainTheoremAStatement]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def projectModule (m : Name) : Bool := m.getRoot == `KM || m.getRoot == `FixedPointTheorems

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- All constants in the type and in the value of a declaration. -/
def refs (ci : ConstantInfo) : List Name :=
  let value := match ci with
    | .thmInfo t => t.value.getUsedConstants.toList
    | .defnInfo d => d.value.getUsedConstants.toList
    | .opaqueInfo d => d.value.getUsedConstants.toList
    | .inductInfo d => d.ctors
    | .ctorInfo d => [d.induct]
    | .recInfo d => d.all
    | _ => []
  ci.type.getUsedConstants.toList ++ value

/-- The declarations that the declarations in `todo` use, directly or indirectly.  Declarations
of Mathlib and Lean are recorded but not opened.  They do not import the project, so they cannot
use a declaration of the project. -/
partial def closure (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then closure env rest seen else
      match env.find? n with
      | none => closure env rest (seen.insert n)
      | some ci =>
        let m := moduleOf env n
        if projectModule m || m.isAnonymous then closure env (refs ci ++ rest) (seen.insert n)
        else closure env rest (seen.insert n)

/-- All axioms used by the given declarations, through Mathlib and Lean as well. -/
def axiomsOf (env : Environment) (roots : List Name) : List Name :=
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  s.axioms.toList

def badAxioms (env : Environment) (roots : List Name) : List Name :=
  (axiomsOf env roots).filter (!allowedAxioms.contains ·)

/-- For a recursive definition `f`, the compiler adds an unsafe copy `f._unsafe_rec`, which no
safe declaration can use.  The copy is not counted, and `f` itself is checked. -/
def suspicious (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.axiomInfo _) | some (.opaqueInfo _) => true
  | some ci =>
    let copy := n matches .str _ "_unsafe_rec"
    (!copy && (ci.isUnsafe || ci.isPartial)) || isExtern env n ||
      (Compiler.getImplementedBy? env n).isSome
  | none => true

/-- Checks that `proof` is a theorem whose type is `∀ parameters, statement parameters`. -/
def sameType (statement proof : Name) : MetaM (Option String) := do
  let some st := (← getEnv).find? statement | return s!"missing proposition {statement}"
  let some th := (← getEnv).find? proof | return s!"missing theorem {proof}"
  unless th matches .thmInfo _ do return s!"{proof} is not a theorem"
  forallTelescope st.type fun xs body => do
    unless body.isProp do return s!"{statement} is not a proposition"
    let wanted ← mkForallFVars xs (mkAppN (mkConst statement) xs)
    if th.type == wanted then return none
    return s!"{proof} does not have the type {statement} with its own parameters"

def provedName : Name → Name
  | .str p s => .str p (s.take 1 |>.toLower |> (· ++ s.drop 1 ++ "_proved"))
  | n => n

/-- The declarations of the project, module by module. -/
def projectConstants (env : Environment) : Array (Name × Array Name) :=
  (env.header.moduleNames.zip (env.header.moduleData.map (·.constNames))).filter
    fun p => projectModule p.1

/-- The definitions `…Statement` in the modules of `folder`. -/
def targets (env : Environment) (folder : Name) : List Name := Id.run do
  let mut out := #[]
  for (m, names) in projectConstants env do
    if folder.isPrefixOf m then
      for n in names do
        if env.find? n matches some (.defnInfo _) | some (.inductInfo _) then
          if let .str _ s := n then
            if s.endsWith "Statement" then out := out.push n
  return (out.qsort Name.lt).toList

run_cmd do
  let env ← getEnv
  let mut errors : Array String := #[]
  -- 1
  for (s, p) in finals do
    match ← liftTermElabM (sameType s p) with
    | none => logInfo m!"1. {p} : {s}"
    | some e => errors := errors.push ("1. " ++ e)
  -- 2
  let targetsA := targets env `KM.PartA
  let targetsB := targets env `KM.PartB
  for s in targetsA ++ targetsB do
    if let some e ← liftTermElabM (sameType s (provedName s)) then
      errors := errors.push ("2. " ++ e)
  logInfo m!"2. propositions with a theorem: {targetsA.length} (PartA), {targetsB.length} (PartB)"
  -- 3
  let usedA := closure env [theoremA]
  let usedB := closure env [theoremB]
  let missingA := targetsA.filter fun s => !usedA.contains (provedName s)
  let missingB := targetsB.filter fun s => !usedB.contains (provedName s)
  unless missingA.all corollariesA.contains && corollariesA.all missingA.contains do
    errors := errors.push s!"3. not used in the proof of Theorem 1(a): {missingA}"
  let expectedB := corollariesB ++ unusedB
  unless missingB.all expectedB.contains && expectedB.all missingB.contains do
    errors := errors.push s!"3. not used in the proof of Theorem 1(b): {missingB}"
  for p in sharedAB do
    unless usedB.contains p do errors := errors.push s!"3. Theorem 1(b) does not use {p}"
  let numberA := targetsA.length - missingA.length
  let numberB := targetsB.length - missingB.length
  logInfo m!"3. propositions used: {numberA} in Theorem 1(a), {numberB} in Theorem 1(b)"
  -- 4
  let foreign := usedA.toList.filter fun n =>
    let m := moduleOf env n
    (`KM.PartB).isPrefixOf m || (`KM.V3).isPrefixOf m || n == `KM.OutcomeDeterminacy
  unless foreign.isEmpty do errors := errors.push s!"4. Theorem 1(a) uses {foreign}"
  for n in forbiddenB do
    unless env.contains n do errors := errors.push s!"4. unknown name in the list: {n}"
    if usedB.contains n then errors := errors.push s!"4. Theorem 1(b) uses {n}"
  let independent := foreign.isEmpty && !forbiddenB.any usedB.contains
  logInfo m!"4. neither theorem uses the other: {independent}"
  -- 5
  let project := (projectConstants env).toList.flatMap (·.2.toList)
  let bad := badAxioms env project
  unless bad.isEmpty do errors := errors.push s!"5. axioms besides the standard three: {bad}"
  let odd := project.filter (suspicious env)
  unless odd.isEmpty do
    errors := errors.push s!"5. axiom, opaque, unsafe, partial, implemented_by or extern: {odd}"
  let theorems := project.filter fun n => env.find? n matches some (.thmInfo _)
  let axioms := axiomsOf env project
  logInfo m!"5. declarations: {project.length}, theorems: {theorems.length}, axioms: {axioms}"
  -- 6
  let control ← liftTermElabM <| withoutModifyingEnv do
    let falseE := mkConst ``False
    addDecl (.axiomDecl
      { name := `Planted.ax, levelParams := [], type := falseE, isUnsafe := false })
    addDecl (.thmDecl
      { name := `Planted.thm, levelParams := [], type := falseE, value := mkConst `Planted.ax })
    let link := mkConst `KM.PartA.MainTheoremAStatement
    let linkType ← inferType link
    addDecl (.defnDecl
      { name := `Planted.link, levelParams := [], type := linkType, value := link,
        hints := .abbrev, safety := .safe })
    let e ← getEnv
    return badAxioms e [`Planted.thm] == [`Planted.ax] && suspicious e `Planted.ax &&
      (closure e [`Planted.link]).contains `KM.PartA.MainTheoremAStatement &&
      (← sameType `KM.V3.MainTheoremStatement
        `KM.PartB.robustDistributionUniqueStatement_proved).isSome &&
      (← sameType `Planted.link `Planted.thm).isSome
  unless control do errors := errors.push "6. a planted violation was not detected"
  logInfo m!"6. planted violations detected: {control}"
  if errors.isEmpty then logInfo m!"ALL CHECKS PASSED"
  else
    let text := "\n".intercalate errors.toList
    throwError m!"FAILED CHECKS:\n{text}"

end KM.Audit
