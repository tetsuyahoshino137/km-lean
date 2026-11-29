import KM
import Lean

open Lean Elab Command

namespace KM.V3.Audit

/-- Share the iterative DFS across all theorem roots. -/
def proofClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots.toArray
  while true do
    let some n := stack.back? | break
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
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

elab "#audit_v3" : command => do
  let env ← getEnv
  let roots := env.constants.toList.filterMap fun (n,ci) => do
    guard ci.isTheorem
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
  for n in roots.mergeSort Name.lt do
    if n.toString.endsWith "Statement_proved" then
      if let some c := env.find? n then logInfo m!"PROVED {n}\n{c.type}"
  let main := proofClosure env [``KM.V3.mainTheoremStatement_proved]
  let needed := [``KM.V3.Comparison.comparisonStatement_proved,
    ``KM.V3.Comparison.averagingStatement_proved, ``KM.V3.Comparison.conditionalControlStatement_proved,
    ``KM.V3.Comparison.sameHistoryStatement_proved, ``KM.V3.Geometry.responseStatement_proved,
    ``KM.V3.Geometry.thresholdStatement_proved, ``KM.V3.Geometry.smallNoiseStatement_proved,
    ``KM.V3.Prior.Data.mixtureStatement_proved, ``KM.V3.Prior.Data.addedTypesStatement_proved,
    ``KM.V3.Prior.Data.originalPayoffsStatement_proved, ``KM.V3.Prior.Data.bneResponseStatement_proved,
    ``KM.V3.Prior.Data.normalStatement_proved, ``KM.V3.Prior.Data.zCloseStatement_proved,
    ``KM.V3.Prior.Data.outcomeSplitStatement_proved, ``KM.V3.Prior.Data.diameterOneStatement_proved,
    ``KM.V3.Prior.Data.diameterTwoStatement_proved, ``KM.V3.Prior.Data.smallContributionStatement_proved,
    ``KM.V3.Prior.Data.largeContributionStatement_proved, ``KM.V3.Prior.Data.largeErrorStatement_proved,
    ``KM.V3.Prior.Data.combinedContributionStatement_proved, ``KM.V3.Prior.Data.comparisonContributionStatement_proved,
    ``KM.V3.Prior.Data.signalContributionStatement_proved, ``KM.V3.Prior.Data.constructionStatement_proved,
    ``KM.V3.Geometry.fixedBeliefStatement_proved, ``KM.Elaboration.bne_exists_of_paper_actions]
  for n in needed do
    unless main.contains n do throwError "Missing theorem in main proof closure {n}"
    logInfo m!"ROUTE {n}"
  let mut reused : NameSet := {}
  for n in main.toList do
    if let some m := owner env n then
      let s := m.toString
      if (s.startsWith "KM." && !s.startsWith "KM.V3.") || s.startsWith "FixedPointTheorems." then
        unless permittedReusedModules.contains s do throwError "Unexpected reused module {m} ({n})"
        reused := reused.insert m
  logInfo m!"REUSED MODULES {reused.toList}"
  logInfo m!"ROUTE AUDIT PASSED. {needed.length} required declarations; {main.size} constants."

#audit_v3
#print axioms KM.V3.mainTheoremStatement_proved
#print axioms KM.V3.nullStatement_proved

end KM.V3.Audit
