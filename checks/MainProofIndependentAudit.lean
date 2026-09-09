import KM.MainProof
import KM.Genericity

/-! Independent import, declaration, and exact-target audit of the final
compiled main theorem and corollary. No additional mathematical assumptions. -/
noncomputable section
open MeasureTheory

#print KM.outcome_determinacy
#print KM.mainTheoremStatement_proved
#print KM.corollaryStatement_proved
#print KM.exceptionalGames_null
#print axioms KM.outcome_determinacy
#print axioms KM.mainTheoremStatement_proved
#print axioms KM.corollaryStatement_proved
#print axioms KM.exceptionalGames_null
#print KM.MainTheoremStatement
#print KM.OutcomeDeterminacy
#print KM.CorollaryStatement
#print KM.KMRobust
#print KM.Elaboration.IsNormal
#print KM.Elaboration.IsEpsilonElaboration
#print KM.Elaboration.outcomeMass
#print KM.Elaboration.outcomeDiameter

namespace KM.IndependentMainAudit
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance mainAuditIndexDecidableEq : DecidableEq I := Classical.decEq I

/-- Explicitly expand the final target to one actual finite elaboration,
nonempty actual BNE, and the supremum over all full BNE outcome pairs. -/
theorem main_expanded (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (g : BaseGame I A) (hg : g ∉ exceptionalGames)
    (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ E : Elaboration I A, E.IsFinite ∧ E.IsEpsilonElaboration g ε ∧
      (∃ σ : E.Strategy, E.IsBNE σ) ∧
      sSup {r : ℝ | ∃ σ σ' : E.Strategy, E.IsBNE σ ∧ E.IsBNE σ' ∧
        r = tv (E.outcomeMass σ) (E.outcomeMass σ')} < ρ :=
  mainTheoremStatement_proved hA g hg ε hε ρ hρ

theorem corollary_expanded (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (g : BaseGame I A) (hg : g ∉ exceptionalGames)
    (a b : ActionProfile I A) (ha : KMRobust g a) (hb : KMRobust g b) : a = b :=
  corollaryStatement_proved hA g hg ha hb

theorem exact_exceptional_set_null : volume (exceptionalGames (I := I) (A := A)) = 0 :=
  exceptionalGames_null

#print axioms main_expanded
#print axioms corollary_expanded
#print axioms exact_exceptional_set_null
end KM.IndependentMainAudit
