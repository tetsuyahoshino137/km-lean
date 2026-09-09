import KM.TotalVariation

/-! The actual finite expectation error induced by a TV perturbation.
Used for the uniform good-type numerator error in realization Stage 2. -/
namespace KM
open scoped BigOperators
variable {B : Type*} [Fintype B]

theorem payoff_difference_le_tv (v p q : B → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ b, |v b| ≤ M) :
    |(∑ b, p b*v b)-(∑ b, q b*v b)| ≤ 2*M*tv p q := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b, |p b*v b-q b*v b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b, |p b-q b| * |v b| := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← sub_mul,abs_mul]
    _ ≤ ∑ b, |p b-q b| * M := Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hv b) (abs_nonneg _)
    _ = 2*M*tv p q := by rw [← Finset.sum_mul]; unfold tv; ring

/-- The error in the original unnormalized numerator from one output
block of raw mass weight. Normalizing the whole elaboration is handled
separately by its actual positive normalizer. -/
theorem weighted_payoff_difference_le_tv (v p q : B → ℝ) {M weight α : ℝ}
    (hM : 0 ≤ M) (hv : ∀ b, |v b| ≤ M) (hw : 0 ≤ weight) (hα : tv p q ≤ α) :
    |weight*(∑ b, p b*v b)-weight*(∑ b, q b*v b)| ≤ 2*weight*M*α := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hw]
  calc
    _ ≤ weight*(2*M*tv p q) := mul_le_mul_of_nonneg_left (payoff_difference_le_tv v p q hM hv) hw
    _ ≤ weight*(2*M*α) := by gcongr
    _ = _ := by ring

#print axioms weighted_payoff_difference_le_tv
end KM
