import KM.Model
import KM.Gate

/-! From actual typewise BNE to the binary best-response conditions used by
helper gates. All hypotheses concerning payoff formulas remain explicit.
The active/passive state arrangement producing these formulas is separate. -/
noncomputable section
namespace KM
open scoped BigOperators

/-- Positive scaling preserves the complete binary support condition,
including both endpoint inequalities and all indifference mixtures. -/
theorem binaryBestResponse_iff_positive_scale {p d c : ℝ} (hc : 0 < c) :
    BinaryBestResponse p (c*d) ↔ BinaryBestResponse p d := by
  constructor
  · rintro ⟨hp0, hp1, hhigh, hlow⟩
    refine ⟨hp0, hp1, fun hp => ?_, fun hp => ?_⟩
    · exact (mul_nonneg_iff_of_pos_left hc).mp (hhigh hp)
    · exact (mul_le_mul_iff_right₀ hc).mp (by simpa using hlow hp)
  · rintro ⟨hp0, hp1, hhigh, hlow⟩
    refine ⟨hp0, hp1, fun hp => ?_, fun hp => ?_⟩
    · exact mul_nonneg hc.le (hhigh hp)
    · exact mul_nonpos_of_nonneg_of_nonpos hc.le (hlow hp)

namespace Elaboration
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
local instance helperIncentivesDecidableEq : DecidableEq I := Classical.decEq I
variable (E : Elaboration I A)

/-- Total expected payoff before division by the type marginal. -/
def expectedPayoffNumerator (σ : E.Strategy) (i : I) (ti : E.Types i) (a : A i) : ℝ :=
  ∑' t : E.State, E.interimNumerator σ i ti a t

theorem interimPayoff_le_iff_numerator_le (σ : E.Strategy) (i : I)
    (ti : E.Types i) (a b : A i) :
    E.interimPayoff σ i ti a ≤ E.interimPayoff σ i ti b ↔
      E.expectedPayoffNumerator σ i ti a ≤ E.expectedPayoffNumerator σ i ti b := by
  exact div_le_div_iff_of_pos_right (E.positive_marginal i ti)

theorem interimPayoff_lt_iff_numerator_lt (σ : E.Strategy) (i : I)
    (ti : E.Types i) (a b : A i) :
    E.interimPayoff σ i ti a < E.interimPayoff σ i ti b ↔
      E.expectedPayoffNumerator σ i ti a < E.expectedPayoffNumerator σ i ti b := by
  exact div_lt_div_iff_of_pos_right (E.positive_marginal i ti)

/-- Any unused action strictly below low has zero probability in an actual BNE. -/
theorem bne_unused_action_zero {σ : E.Strategy} (hσ : E.IsBNE σ)
    (i : I) (ti : E.Types i) (high low : A i)
    (hunused : ∀ a, a ≠ high → a ≠ low →
      E.interimPayoff σ i ti a < E.interimPayoff σ i ti low) :
    ∀ a, a ≠ high → a ≠ low → σ i ti a = 0 := by
  intro a hah hal
  by_contra hzero
  have hpos : 0 < σ i ti a := lt_of_le_of_ne ((σ i ti).nonneg a) (Ne.symm hzero)
  exact (not_le_of_gt (hunused a hah hal)) (hσ i ti a hpos low)

/-- A distribution supported on two distinct actions has complementary masses. -/
theorem low_probability_eq_one_sub_high {σ : E.Strategy}
    (i : I) (ti : E.Types i) (high low : A i) (hdistinct : high ≠ low)
    (hsupport : ∀ a, a ≠ high → a ≠ low → σ i ti a = 0) :
    σ i ti low = 1 - σ i ti high := by
  classical
  have hsum : σ i ti high + σ i ti low = 1 := by
    calc
      σ i ti high + σ i ti low =
          ∑ a : A i, ((if a = high then σ i ti high else 0) +
            (if a = low then σ i ti low else 0)) := by simp [Finset.sum_add_distrib]
      _ = ∑ a : A i, σ i ti a := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases hah : a = high
        · subst a
          simp [hdistinct]
        · by_cases hal : a = low
          · subst a
            simp [Ne.symm hdistinct]
          · simp [hah, hal, hsupport a hah hal]
      _ = 1 := (σ i ti).finite_total
  linarith

/-- The full typewise best-response condition implies the binary condition
for high versus low, after unused strictly dominated actions are eliminated. -/
theorem bne_binary_best_response {σ : E.Strategy} (hσ : E.IsBNE σ)
    (i : I) (ti : E.Types i) (high low : A i) (hdistinct : high ≠ low)
    (hunused : ∀ a, a ≠ high → a ≠ low →
      E.interimPayoff σ i ti a < E.interimPayoff σ i ti low) :
    BinaryBestResponse (σ i ti high)
      (E.expectedPayoffNumerator σ i ti high - E.expectedPayoffNumerator σ i ti low) := by
  have hlow := E.low_probability_eq_one_sub_high i ti high low hdistinct
    (E.bne_unused_action_zero hσ i ti high low hunused)
  refine ⟨(σ i ti).nonneg high, (σ i ti).mass_le_one high, ?_, ?_⟩
  · intro hhigh
    exact sub_nonneg.mpr ((E.interimPayoff_le_iff_numerator_le σ i ti low high).mp
      (hσ i ti high hhigh low))
  · intro hhigh
    have hlowpos : 0 < σ i ti low := by linarith
    exact sub_nonpos.mpr ((E.interimPayoff_le_iff_numerator_le σ i ti high low).mp
      (hσ i ti low hlowpos high))

/-- Equivalent input form using only the explicit unnormalized payoff table. -/
theorem bne_binary_best_response_of_numerator {σ : E.Strategy} (hσ : E.IsBNE σ)
    (i : I) (ti : E.Types i) (high low : A i) (hdistinct : high ≠ low)
    (hunused : ∀ a, a ≠ high → a ≠ low →
      E.expectedPayoffNumerator σ i ti a < E.expectedPayoffNumerator σ i ti low) :
    BinaryBestResponse (σ i ti high)
      (E.expectedPayoffNumerator σ i ti high - E.expectedPayoffNumerator σ i ti low) := by
  apply E.bne_binary_best_response hσ i ti high low hdistinct
  intro a hah hal
  exact (E.interimPayoff_lt_iff_numerator_lt σ i ti a low).mpr (hunused a hah hal)

/-- Two helper coordinates in the existing elaboration produce the exact gate
output at every BNE satisfying the displayed payoff formulas. No new strategic
players or abstract equilibrium predicate occur in this statement. -/
theorem bne_gate_output_eq_clip {σ : E.Strategy} (hσ : E.IsBNE σ)
    (i j : I) (controllerType : E.Types i) (outputType : E.Types j)
    (controllerHigh controllerLow : A i) (outputHigh outputLow : A j)
    (hcDistinct : controllerHigh ≠ controllerLow) (hoDistinct : outputHigh ≠ outputLow)
    (hcUnused : ∀ a, a ≠ controllerHigh → a ≠ controllerLow →
      E.expectedPayoffNumerator σ i controllerType a <
        E.expectedPayoffNumerator σ i controllerType controllerLow)
    (hoUnused : ∀ a, a ≠ outputHigh → a ≠ outputLow →
      E.expectedPayoffNumerator σ j outputType a <
        E.expectedPayoffNumerator σ j outputType outputLow)
    (ell controllerScale outputScale : ℝ)
    (hcScale : 0 < controllerScale) (hoScale : 0 < outputScale)
    (hcFormula :
      E.expectedPayoffNumerator σ i controllerType controllerHigh -
        E.expectedPayoffNumerator σ i controllerType controllerLow =
        controllerScale * (ell - σ j outputType outputHigh))
    (hoFormula :
      E.expectedPayoffNumerator σ j outputType outputHigh -
        E.expectedPayoffNumerator σ j outputType outputLow =
        outputScale * (σ i controllerType controllerHigh - 1/2)) :
    σ j outputType outputHigh = clip01 ell := by
  have hc := E.bne_binary_best_response_of_numerator hσ i controllerType
    controllerHigh controllerLow hcDistinct hcUnused
  have ho := E.bne_binary_best_response_of_numerator hσ j outputType
    outputHigh outputLow hoDistinct hoUnused
  rw [hcFormula] at hc
  rw [hoFormula] at ho
  exact gate_output_eq_clip
    ((binaryBestResponse_iff_positive_scale hcScale).mp hc)
    ((binaryBestResponse_iff_positive_scale hoScale).mp ho)

#print axioms bne_binary_best_response
#print axioms bne_binary_best_response_of_numerator
#print axioms bne_gate_output_eq_clip
end Elaboration
end KM
