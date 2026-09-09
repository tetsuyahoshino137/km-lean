import Mathlib

/-! A finite conditional expectation calculation with the summation
kernels opaque. Positivity/probability are not needed beyond nonzero marginal. -/
noncomputable section
namespace KM
open scoped BigOperators

theorem finite_conditional_numerator {Ω B : Type*} [Fintype Ω] [Fintype B]
    (w : Ω → ℝ) (r : Ω → B → ℝ) (v : B → ℝ) (P : Ω → Prop) [DecidablePred P]
    {m : ℝ} (hm : m ≠ 0) :
    (∑ ω, if P ω then w ω*(∑ b, r ω b*v b) else 0) =
      m*(∑ b, v b*((∑ ω, if P ω then w ω*r ω b else 0)/m)) := by
  rw [Finset.mul_sum]
  have hc (b : B) : m*(v b*((∑ ω, if P ω then w ω*r ω b else 0)/m)) =
      (∑ ω, if P ω then w ω*r ω b else 0)*v b := by field_simp
  simp_rw [hc,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : P ω
  · simp only [if_pos h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp [h]

#print axioms finite_conditional_numerator
end KM
