import KM.ActualOriginalNumerator
import KM.FeedbackMergedOriginalNumerator

noncomputable section
namespace KM.FeedbackMergedPayoff
open TimeAgentFeedback TimeAgentPayoff GoodTypeCorrection
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance actualBaseIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance actualBasePropDecidable (P : Prop) : Decidable P := Classical.propDecidable P

/-- The actual original-state numerator used by the merged-game proof is
the same conditional-belief evaluation used by idealScores. -/
theorem baseNumerator_actual_restriction {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (E : Elaboration I A) (ι : ∀ i, Types I A N → E.Types i) (σ : E.Strategy)
    (i : I) (t : Types I A N) (a : A i) :
    baseNumerator (commonPrior N hN) (fun j tj => σ j (ι j tj)) g i t a =
      typeMarginal I (commonPrior N hN) i t * evaluateBelief g i
        (opponentBelief hN (FeedbackImplementation.originalRestriction E ι σ) i t) a := by
  have h := rawOriginalNumerator_eq hN g (FeedbackImplementation.originalRestriction E ι σ) i t a
  refine Eq.trans ?_ h
  unfold baseNumerator rawOriginalNumerator
  apply Finset.sum_congr (by ext; simp)
  intro u _
  by_cases ht : u i = t <;> simp only [ht,ite_true,ite_false]
  congr 1

#print axioms baseNumerator_actual_restriction
end KM.FeedbackMergedPayoff
