import KM.V3.Comparison
import KM.V3.Null
import Lean

open Lean Elab Command

/-- One iterative traversal per group of roots. -/
private def proofClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots.toArray
  while true do
    let some name := stack.back? | break
    stack := stack.pop
    if seen.contains name then continue
    seen := seen.insert name
    if let some ci := env.find? name then
      for dep in ci.getUsedConstantsAsSet.toList do
        if !seen.contains dep then stack := stack.push dep
  return seen

elab "#check_comparison" : command => do
  let env ← getEnv
  let cl := proofClosure env [``KM.V3.Comparison.comparisonStatement_proved]
  for n in [``KM.V3.Comparison.averagingStatement_proved, ``KM.V3.Comparison.backwardStep,
      ``KM.V3.Comparison.conditionalControlStatement_proved, ``KM.V3.Comparison.sameHistoryStatement_proved,
      ``KM.V3.Comparison.conditionalValue_tower, ``KM.V3.Comparison.terminalSumStatement_proved] do
    unless cl.contains n do throwError "Missing comparison proof dependency {n}"
    logInfo m!"Verified comparison proof dependency {n}"
  for n in (proofClosure env [``KM.V3.Comparison.comparisonStatement_proved, ``KM.V3.nullStatement_proved]).toList do
    if let some (.axiomInfo _) := env.find? n then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do throwError "Unexpected axiom {n}"
  logInfo "Comparison route and foundations passed."

#check_comparison
#print axioms KM.V3.Comparison.comparisonStatement_proved
#print axioms KM.V3.nullStatement_proved
