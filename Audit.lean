import KM
import Lean

open Lean Elab Command

namespace KM.V3.Audit

/-- Share the iterative DFS across all theorem roots. -/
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
   "KM.NashMap", "KM.Regularization", "KM.ProductTV", "FixedPointTheorems.brouwer",
   "FixedPointTheorems.convex_homeos", "FixedPointTheorems.apply_cubical_sperner",
   "FixedPointTheorems.cubical_sperner", "FixedPointTheorems.cubical_sperner_prep"]

/-- A named, frozen proposition paired with its public kernel theorem. -/
private def appendixClaims : List (Name × Name) :=
  [(``KM.V3.Comparison.TerminalSumStatement, ``KM.V3.Comparison.terminalSumStatement_proved),
   (``KM.V3.Comparison.AveragingStatement, ``KM.V3.Comparison.averagingStatement_proved),
   (``KM.V3.Comparison.ConditionalControlStatement, ``KM.V3.Comparison.conditionalControlStatement_proved),
   (``KM.V3.Comparison.SameHistoryStatement, ``KM.V3.Comparison.sameHistoryStatement_proved),
   (``KM.V3.Comparison.ComparisonStatement, ``KM.V3.Comparison.comparisonStatement_proved),
   (``KM.V3.Geometry.ChooseConstantsStatement, ``KM.V3.Geometry.chooseConstantsStatement_proved),
   (``KM.V3.Geometry.FixedBeliefStatement, ``KM.V3.Geometry.fixedBeliefStatement_proved),
   (``KM.V3.Geometry.GapStatement, ``KM.V3.Geometry.gapStatement_proved),
   (``KM.V3.Geometry.ResponseStatement, ``KM.V3.Geometry.responseStatement_proved),
   (``KM.V3.Geometry.ThresholdStatement, ``KM.V3.Geometry.thresholdStatement_proved),
   (``KM.V3.Geometry.ChooseNStatement, ``KM.V3.Geometry.chooseNStatement_proved),
   (``KM.V3.Geometry.SmallNoiseStatement, ``KM.V3.Geometry.smallNoiseStatement_proved),
   (``KM.V3.Prior.Data.SignalFormulaStatement, ``KM.V3.Prior.Data.signalFormulaStatement_proved),
   (``KM.V3.Prior.Data.TotalMassStatement, ``KM.V3.Prior.Data.totalMassStatement_proved),
   (``KM.V3.Prior.Data.ConstructionStatement, ``KM.V3.Prior.Data.constructionStatement_proved),
   (``KM.V3.Prior.Data.NumeratorBridgeStatement, ``KM.V3.Prior.Data.numeratorBridgeStatement_proved),
   (``KM.V3.Prior.Data.RuleRangeStatement, ``KM.V3.Prior.Data.ruleRangeStatement_proved),
   (``KM.V3.Prior.Data.RuleIdentitiesStatement, ``KM.V3.Prior.Data.ruleIdentitiesStatement_proved),
   (``KM.V3.Prior.Data.MixtureStatement, ``KM.V3.Prior.Data.mixtureStatement_proved),
   (``KM.V3.Prior.Data.ChiIdentityStatement, ``KM.V3.Prior.Data.chiIdentityStatement_proved),
   (``KM.V3.Prior.Data.AddedTypesStatement, ``KM.V3.Prior.Data.addedTypesStatement_proved),
   (``KM.V3.Prior.Data.SmallContributionStatement, ``KM.V3.Prior.Data.smallContributionStatement_proved),
   (``KM.V3.Prior.Data.LargeContributionStatement, ``KM.V3.Prior.Data.largeContributionStatement_proved),
   (``KM.V3.Prior.Data.LargeErrorStatement, ``KM.V3.Prior.Data.largeErrorStatement_proved),
   (``KM.V3.Prior.Data.CombinedContributionStatement, ``KM.V3.Prior.Data.combinedContributionStatement_proved),
   (``KM.V3.Prior.Data.ComparisonContributionStatement, ``KM.V3.Prior.Data.comparisonContributionStatement_proved),
   (``KM.V3.Prior.Data.SignalContributionStatement, ``KM.V3.Prior.Data.signalContributionStatement_proved),
   (``KM.V3.Prior.Data.OriginalPayoffsStatement, ``KM.V3.Prior.Data.originalPayoffsStatement_proved),
   (``KM.V3.Prior.Data.BNEResponseStatement, ``KM.V3.Prior.Data.bneResponseStatement_proved),
   (``KM.V3.Prior.Data.NormalStatement, ``KM.V3.Prior.Data.normalStatement_proved),
   (``KM.V3.Prior.Data.ZCloseStatement, ``KM.V3.Prior.Data.zCloseStatement_proved),
   (``KM.V3.Prior.Data.OutcomeSplitStatement, ``KM.V3.Prior.Data.outcomeSplitStatement_proved),
   (``KM.V3.Prior.Data.DiameterOneStatement, ``KM.V3.Prior.Data.diameterOneStatement_proved),
   (``KM.V3.Prior.Data.DiameterTwoStatement, ``KM.V3.Prior.Data.diameterTwoStatement_proved)]

private def mainProof := ``KM.V3.mainTheoremStatement_proved
private def nullProof := ``KM.V3.nullStatement_proved
private def finiteUnique := `KM.V3.finiteRobustDistributionUniqueStatement_proved
private def countableUnique := `KM.V3.robustDistributionUniqueStatement_proved
private def mixedUnique := `KM.V3.robustMixedProfileUniqueStatement_proved

private def corollaryClaims : List (Name × Name) :=
  [(`KM.V3.FiniteRobustDistributionUniqueStatement, finiteUnique),
   (`KM.V3.RobustDistributionUniqueStatement, countableUnique),
   (`KM.V3.RobustMixedProfileUniqueStatement, mixedUnique)]

private def frozenModules : List Name :=
  [`KM.V3.MainTargets, `KM.V3.ComparisonTargets, `KM.V3.GeometryTargets,
   `KM.V3.PriorTargets, `KM.V3.ProofTargets, `KM.V3.CorollaryTargets]

/-- Check the application of the frozen constant without unfolding it.
Every binder occurs as one argument, with the same type and binder information.
Lean may introduce independent typeclass parameters in a different order. -/
private def checkType (env : Environment) (target proof : Name) : CommandElabM Unit := do
  let some (.defnInfo t) := env.find? target | throwError "Missing frozen definition {target}"
  let some (.thmInfo p) := env.find? proof | throwError "Missing kernel theorem {proof}"
  unless (owner env target).any frozenModules.contains do throwError "Target outside frozen modules: {target}"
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
        unless d.type == domain && d.binderInfo == bi do
          throwError "Target parameter mismatch in {proof}: {a}, expected {domain}, found {d.type}"
        if a != x then
          unless bi == .instImplicit && (← x.fvarId!.getDecl).binderInfo == .instImplicit do
            throwError "Reordered term parameters in {proof}"
          reordered := true
        targetType := body.instantiate1 a
      unless targetType == .sort .zero do throwError "Target does not return Prop at this application: {target}"
      return reordered
  if reordered then logInfo m!"INDEPENDENT INSTANCE ORDER {proof}"
  logInfo m!"PROVED {proof}\n{p.type}"

private def requireIn (deps : NameSet) (root n : Name) : CommandElabM Unit := do
  unless deps.contains n do throwError "Missing declaration in proof closure of {root}: {n}"
  logInfo m!"ROUTE {root} -> {n}"

private def checkReuse (env : Environment) (deps : NameSet) : CommandElabM Unit := do
  let mut reused : NameSet := {}
  for n in deps.toList do
    if let some m := owner env n then
      let s := m.toString
      if (s.startsWith "KM." && !s.startsWith "KM.V3.") || s.startsWith "FixedPointTheorems." then
        unless permittedReusedModules.contains s do throwError "Unexpected reused module {m} ({n})"
        reused := reused.insert m
  logInfo m!"REUSED MODULES {reused.toList}"

elab "#audit_v3" : command => do
  let env ← getEnv
  let roots := env.constants.toList.filterMap fun (n,ci) => do
    let .thmInfo _ := ci | none
    let mod ← owner env n
    guard (mod.toString.startsWith "KM.V3.")
    return n
  let everything := proofClosure env roots
  let mut axs : NameSet := {}
  for n in everything.toList do
    if let some (.axiomInfo _) := env.find? n then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do throwError "Unexpected axiom {n}"
      axs := axs.insert n
  logInfo m!"AXIOM AUDIT PASSED. {roots.length} public/private V3 theorems; {everything.size} constants; axioms {axs.toList}"
  let pairs := appendixClaims ++ [(``KM.V3.MainTheoremStatement, mainProof),
    (``KM.V3.NullStatement, nullProof)] ++ corollaryClaims
  for (target, proof) in pairs do checkType env target proof
  let proofs := pairs.map Prod.snd
  for n in roots do
    if n.toString.endsWith "_proved" && !proofs.contains n then
      throwError "Unaudited proof declaration {n}"
  let targets := pairs.map Prod.fst
  let predicate := ``KM.V3.Geometry.ConstantsStatement
  for (n, ci) in env.constants.toList do
    if ci.isDefinition && n.toString.endsWith "Statement" && (owner env n).any frozenModules.contains then
      unless targets.contains n || n == predicate do throwError "Unaudited frozen proposition {n}"
  let some choose := env.find? ``KM.V3.Geometry.ChooseConstantsStatement | throwError "Missing constant-choice statement"
  unless choose.getUsedConstantsAsSet.contains predicate do throwError "Missing constants predicate in its existence statement"
  logInfo m!"TYPE AUDIT PASSED. {pairs.length} exact frozen theorem types; constants predicate occurs in ChooseConstantsStatement."
  let main := proofClosure env [mainProof]
  for (_, n) in appendixClaims do requireIn main mainProof n
  requireIn main mainProof ``KM.Elaboration.bne_exists_of_paper_actions
  for (_, root) in corollaryClaims do
    let deps := proofClosure env [root]
    requireIn deps root mainProof
    if root == finiteUnique then
      -- Check the triangle and diameter estimates used in the corollary's own argument.
      let localRoute := proofClosure env [root] [mainProof]
      requireIn localRoute root ``KM.tv_triangle
      requireIn localRoute root ``KM.Elaboration.tv_le_outcomeDiameter
    if root == countableUnique then requireIn deps root finiteUnique
    if root == mixedUnique then
      requireIn deps root countableUnique
      requireIn (proofClosure env [root] [countableUnique]) root `KM.V3.independentAction_marginal
    for forbidden in [``KM.KMRobust, ``KM.atMostOneRobust_of_outcomeDeterminacy] do
      if deps.contains forbidden then throwError "Pure-action declaration used by {root}: {forbidden}"
  checkReuse env (proofClosure env ([mainProof, nullProof] ++ corollaryClaims.map Prod.snd))
  logInfo m!"ROUTE AUDIT PASSED. {appendixClaims.length + 1} required dependencies of Theorem 1; {main.size} constants."

#audit_v3
#print axioms KM.V3.mainTheoremStatement_proved
#print axioms KM.V3.nullStatement_proved
#print axioms KM.V3.finiteRobustDistributionUniqueStatement_proved
#print axioms KM.V3.robustDistributionUniqueStatement_proved
#print axioms KM.V3.robustMixedProfileUniqueStatement_proved

end KM.V3.Audit
