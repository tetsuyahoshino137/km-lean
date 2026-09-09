import KM.GoodTypeCorrection
import KM.FeedbackImplementationLimit
import KM.FiniteConditionalNumerator

/-! The actual raw original-state payoff numerator equals the positive
type marginal times evaluation under the actual correlated opponent belief. -/
noncomputable section
set_option maxHeartbeats 300000
namespace KM.TimeAgentPayoff
open TimeAgentFeedback NoisePrior GoodTypeCorrection
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance actualNumeratorIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance actualNumeratorPropDecidable (P : Prop) : Decidable P := Classical.propDecidable P

def rawOriginalNumerator {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (x : Strategy I A N) (i : I) (t : Types I A N) (a : A i) : ℝ :=
  ∑ u : I → Types I A N, if u i = t then
    commonPrior N hN u * ∑ b : OpponentProfile A i,
      (∏ j : {j : I // j ≠ i}, x.val ⟨j,u j⟩ (b j))*g i (combineAction i a b)
    else 0

theorem rawOriginalNumerator_eq {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (x : Strategy I A N) (i : I) (t : Types I A N) (a : A i) :
    rawOriginalNumerator hN g x i t a =
      typeMarginal I (commonPrior N hN) i t *
        evaluateBelief g i (opponentBelief hN x i t) a := by
  have hm : typeMarginal I (commonPrior N hN) i t ≠ 0 :=
    ne_of_gt (prior_positive_marginal hN i t)
  unfold rawOriginalNumerator evaluateBelief opponentBelief
  have h := finite_conditional_numerator (commonPrior N hN).mass
    (fun u (b : OpponentProfile A i) => ∏ j : {j : I // j ≠ i}, x.val ⟨j,u j⟩ (b j))
    (fun b => g i (combineAction i a b)) (fun u => u i = t) hm
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply Finset.sum_congr (by ext; simp)
    intro u _
    by_cases ht : u i = t <;> simp [ht]
  · apply congrArg (fun z : ℝ => typeMarginal I (commonPrior N hN) i t*z)
    apply Finset.sum_congr (by ext; simp)
    intro b _
    apply congrArg (fun z : ℝ => g i (combineAction i a b)*(z/typeMarginal I (commonPrior N hN) i t))
    apply Finset.sum_congr (by ext; simp)
    intro u _
    by_cases ht : u i = t <;> simp [ht]

theorem insertAction_eq_combineAction (E : Elaboration I A)
    (i : I) (a : A i) (b : OpponentProfile A i) : E.insertAction i a b = combineAction i a b := by
  funext j
  by_cases hj : j = i <;> simp [Elaboration.insertAction,combineAction,hj]

theorem rawOriginalNumerator_restriction {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (E : Elaboration I A) (ι : ∀ i, Types I A N → E.Types i) (σ : E.Strategy)
    (i : I) (t : Types I A N) (a : A i) :
    (∑ u : I → Types I A N, if u i = t then
      commonPrior N hN u * ∑ b : OpponentProfile A i,
        (∏ j : {j : I // j ≠ i}, σ j (ι j (u j)) (b j))*g i (E.insertAction i a b)
      else 0) =
      typeMarginal I (commonPrior N hN) i t * evaluateBelief g i
        (opponentBelief hN (FeedbackImplementation.originalRestriction E ι σ) i t) a := by
  rw [← rawOriginalNumerator_eq]
  unfold rawOriginalNumerator
  apply Finset.sum_congr (by ext; simp)
  intro u _
  by_cases ht : u i = t
  · simp only [if_pos ht]
    congr 1
  · simp [ht]

#print axioms rawOriginalNumerator_eq
#print axioms rawOriginalNumerator_restriction
end KM.TimeAgentPayoff
