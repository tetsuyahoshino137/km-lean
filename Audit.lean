import KM
import Lean

open Lean Elab Command

namespace KM.Nested.Audit

/-- Share the iterative DFS across all theorem roots, traversing types and values. -/
def proofClosure (env : Environment) (roots : List Name) (stopAt : List Name := []) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots.toArray
  while true do
    let some n := stack.back? | break
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if stopAt.contains n then continue
    if let some ci := env.find? n then
      for dep in ci.getUsedConstantsAsSet.toList do
        unless seen.contains dep do stack := stack.push dep
  return seen

private def owner (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

private def permittedReusedModules : List String :=
  ["KM.Model", "KM.TotalVariation", "KM.Corollary", "KM.FiniteBNE", "KM.FeedbackExistence",
   "KM.V3.MainTargets", "KM.V3.Null", "KM.V3.CorollaryTargets", "KM.V3.ProductMarginal", "KM.NashMap", "KM.Regularization", "KM.ProductTV", "FixedPointTheorems.brouwer",
   "FixedPointTheorems.convex_homeos", "FixedPointTheorems.apply_cubical_sperner",
   "FixedPointTheorems.cubical_sperner", "FixedPointTheorems.cubical_sperner_prep"]

/-- Check the application of the frozen constant without unfolding it.
Every parameter occurs exactly once without specialization or additional hypotheses.
For the five final proofs also inspect binder annotations. For auxiliary proofs
allow independent arguments to be presented in a different order or implicitly. -/
private def checkType (env : Environment) (target proof : Name) (checkBinders : Bool := true) : CommandElabM Unit := do
  let some (.defnInfo t) := env.find? target | throwError "Missing frozen definition {target}"
  let some (.thmInfo p) := env.find? proof | throwError "Missing kernel theorem {proof}"
  
  unless t.levelParams == p.levelParams do throwError "Universe parameters differ for {proof}"
  let reordered ← liftTermElabM do
    Meta.forallTelescope p.type fun xs result => do
      unless result.getAppFn == .const target (t.levelParams.map Level.param) do
        throwError "Wrong frozen conclusion in {proof}: {result}"
      let args := result.getAppArgs
      unless args.size == xs.size && args.toList.eraseDups.length == xs.size do
        throwError "Missing, repeated or extra bound arguments in {proof}"
      let mut targetType := t.type
      let mut reordered := false
      for (a, x) in args.zip xs do
        unless a.isFVar && xs.contains a do
          throwError "Specialized target argument in {proof}: {a}"
        let .forallE _ domain body bi := targetType | throwError "Too many arguments to {target} in {proof}"
        let d ← a.fvarId!.getDecl
        unless d.type == domain && (!checkBinders || d.binderInfo == bi) do
          throwError "Target parameter mismatch in {proof}: {a}, expected {domain}, found {d.type}"
        if a != x then
          unless !checkBinders || (bi == .instImplicit && (← x.fvarId!.getDecl).binderInfo == .instImplicit) do
            throwError "Reordered term parameters in {proof}"
          reordered := true
        targetType := body.instantiate1 a
      unless targetType == .sort .zero do throwError "Target does not return Prop at this application: {target}"
      return reordered
  if reordered then logInfo m!"INDEPENDENT PARAMETER ORDER {proof}"
  logInfo m!"PROVED {proof}\n{p.type}"

private def requireIn (deps : NameSet) (root n : Name) : CommandElabM Unit := do
  unless deps.contains n do throwError "Missing declaration in proof closure of {root}: {n}"
  logInfo m!"ROUTE {root} -> {n}"

private def finalClaims : List (Name × Name) :=
  [(`KM.V3.MainTheoremStatement, `KM.Nested.mainTheoremStatement_proved),
   (`KM.V3.NullStatement, `KM.V3.nullStatement_proved),
   (`KM.V3.FiniteRobustDistributionUniqueStatement, `KM.Nested.finiteRobustDistributionUniqueStatement_proved),
   (`KM.V3.RobustDistributionUniqueStatement, `KM.Nested.robustDistributionUniqueStatement_proved),
   (`KM.V3.RobustMixedProfileUniqueStatement, `KM.Nested.robustMixedProfileUniqueStatement_proved)]

private def theoremKind : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

private def project (m : Name) : Bool :=
  m == `KM || m.toString.startsWith "KM." || m.toString.startsWith "FixedPointTheorems."

/-- Only value edges within the local libraries. The separate full closure
above is used for axioms, including dependencies through declaration types. -/
private def valueDeps (env : Environment) (n : Name) : List Name := Id.run do
  let some ci := env.find? n | return []
  let some v := ci.value? true | return []
  return v.getUsedConstantsAsSet.toList.filter fun dep => (owner env dep).any project

private def route (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := #[root]
  while true do
    let some n := stack.back? | break
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    for dep in valueDeps env n do
      unless seen.contains dep do stack := stack.push dep
  return seen

private def milestones : List (Name × List Name) := [
  (`KM.Nested.mainTheoremStatement_proved, [`KM.Nested.parametersStatement_proved,
    `KM.Nested.finite_experiment, `KM.Nested.normalBoundStatement_proved,
    `KM.Elaboration.bne_exists_of_paper_actions, `KM.Nested.diameterStatement_proved]),
  (`KM.Nested.finite_experiment, [`KM.Nested.removal, `KM.Nested.mass_eq, `KM.Nested.list_marginal]),
  (`KM.Nested.list_marginal, [`KM.Nested.draw_weight, `KM.Nested.drawK_marginal]),
  (`KM.Nested.interim, [`KM.Nested.list_pay, `KM.Nested.extra_pay, `KM.Nested.commit,
    `KM.Nested.transfer, `KM.Nested.drawK_opponents, `KM.Nested.X_final]),
  (`KM.Nested.pairingStatement_proved, [`KM.Nested.gridMatchStatement_proved,
    `KM.Nested.deltaStatement_proved, `KM.Nested.X_child]),
  (`KM.Nested.lastStatement_proved, [`KM.Nested.nearCountStatement_proved,
    `KM.Nested.tieStatement_proved, `KM.Nested.supportStatement_proved, `KM.Nested.Q_terminal,
    `KM.Nested.convexStatement_proved, `KM.Nested.pairingStatement_proved]),
  (`KM.Nested.stepStatement_proved, [`KM.Nested.newRStatement_proved,
    `KM.Nested.pairingStatement_proved, `KM.Nested.convexStatement_proved]),
  (`KM.Nested.backwardStatement_proved, [`KM.Nested.lastStatement_proved, `KM.Nested.stepStatement_proved]),
  (`KM.Nested.forwardStatement_proved, [`KM.Nested.backwardStatement_proved, `KM.Nested.X_zero]),
  (`KM.Nested.listTVStatement_proved, [`KM.Nested.nu_prefix, `KM.Nested.draw_product,
    `KM.Nested.forwardStatement_proved, `KM.Nested.productGapStatement_proved]),
  (`KM.Nested.normalBoundStatement_proved, [`KM.Nested.normal, `KM.Nested.transfer,
    `KM.Nested.irregularStatement_proved, `KM.Nested.chebyshevStatement_proved,
    `KM.Nested.massBoundStatement_proved]),
  (`KM.Nested.outcomeTVStatement_proved, [`KM.Nested.incentives, `KM.Nested.interim,
    `KM.Nested.listTVStatement_proved, `KM.Nested.outcomeSplitStatement_proved]),
  (`KM.Nested.diameterStatement_proved, [`KM.Elaboration.outcomeDistances_nonempty,
    `KM.Nested.outcomeTVStatement_proved]),
  (`KM.Nested.finiteRobustDistributionUniqueStatement_proved,
    [`KM.Elaboration.tv_le_outcomeDiameter, `KM.tv_triangle]),
  (`KM.Nested.robustDistributionUniqueStatement_proved, [`KM.Nested.finiteRobustDistributionUniqueStatement_proved]),
  (`KM.Nested.robustMixedProfileUniqueStatement_proved,
    [`KM.Nested.robustDistributionUniqueStatement_proved, `KM.V3.independentAction_marginal])]

elab "#audit_nested" : command => do
  let env ← getEnv
  let main := `KM.Nested.mainTheoremStatement_proved
  let reachable := route env main
  for m in env.header.moduleNames.filter project do
    unless m == `KM || m.toString.startsWith "KM.Nested." || permittedReusedModules.contains m.toString do
      throwError "Unapproved module {m}"
  let mut localNames : List Name := []
  for m in env.header.moduleNames, d in env.header.moduleData do
    if project m then localNames := d.constNames.toList ++ localNames
  let kernelRoots := localNames.filter fun n => n != `KM.Nested.err._unsafe_rec
  -- Structural recursion generates this compiler-only mirror of err.
  -- Check that no other project declaration reaches it, even via its type.
  let kernelDeps := proofClosure env kernelRoots
  if kernelDeps.contains `KM.Nested.err._unsafe_rec then
    throwError "Compiler mirror used in the logical environment"
  logInfo "CHECKED compiler-generated err._unsafe_rec absent from every logical closure"
  let mut targets : NameSet := {}
  for n in localNames do
    let some ci := env.find? n | throwError "Unknown {n}"
    if (ci.isPartial || ci.isUnsafe) && n != `KM.Nested.err._unsafe_rec then
      throwError "Unexpected declaration {n}"
    match ci with
    | .axiomInfo _ | .opaqueInfo _ => throwError "Unexpected declaration kind {n}"
    | _ => pure ()
    if (owner env n).any (fun m => m.toString.startsWith "KM.Nested.") then
      if ci.isDefinition && n.toString.endsWith "Statement" then targets := targets.insert n
      if theoremKind ci || ci.isDefinition then
        logInfo m!"OWNER {n} {(owner env n).getD .anonymous}"
        if theoremKind ci then
          for dep in valueDeps env n do
            if (env.find? dep).any theoremKind then logInfo m!"EDGE {n} {dep}"
  let allDeps := proofClosure env localNames
  let mut axes : NameSet := {}
  for n in allDeps.toList do
    if let some (.axiomInfo _) := env.find? n then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do throwError "Unexpected axiom {n}"
      axes := axes.insert n
  let allMain := proofClosure env [main]
  for n in allMain.toList do
    let m := (owner env n).getD .anonymous
    if [`KM.V3.Null, `KM.Nested.Corollary, `KM.V3.CorollaryTargets].contains m ||
        [`KM.KMRobust, `KM.atMostOneRobust_of_outcomeDeterminacy].contains n then
      throwError "Unexpected main dependency {n} from {m}"
  for (target,proof) in finalClaims do checkType env target proof
  let rows ← IO.FS.readFile "checks/route.tsv"
  let mut count := 0
  let mut required := 0
  for row in rows.splitOn "\n" do
    if row.isEmpty then continue
    let [kind,t,p] := row.splitOn "\t" | throwError "Malformed route entry {row}"
    let target := t.toName
    let proof := p.toName
    unless targets.contains target do throwError "Unrecognized or repeated target {target}"
    targets := targets.erase target
    checkType env target proof false
    if kind == "required" then
      requireIn reachable main proof
      required := required + 1
    else
      unless kind == "supplement" && target == `KM.Nested.DeckStatement do
        throwError "Unrecognized supplemental check {target}"
    count := count + 1
  unless count == 57 && required == 56 && targets.isEmpty do
    throwError "Incomplete freeze check {count} {required} {targets.toList}"
  for (step, requiredNames) in milestones do
    let deps := route env step
    for dep in requiredNames do requireIn deps step dep
  for (_,proof) in finalClaims.drop 2 do requireIn (route env proof) proof main
  logInfo m!"AUDIT PASSED: {localNames.length} project constants, {allDeps.size} reachable constants, axioms {axes.toList}, {count} targets, {required} required proofs, {reachable.size} local value dependencies of Theorem 1."

#audit_nested

#check KM.Nested.mainTheoremStatement_proved
#print axioms KM.Nested.mainTheoremStatement_proved
#print axioms KM.V3.nullStatement_proved
#print axioms KM.Nested.finiteRobustDistributionUniqueStatement_proved
#print axioms KM.Nested.robustDistributionUniqueStatement_proved
#print axioms KM.Nested.robustMixedProfileUniqueStatement_proved

end KM.Nested.Audit
