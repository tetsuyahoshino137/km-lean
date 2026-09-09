import KM.C1Evolution

/-! Elementary global Hölder interpolation and the actual nonlinear forcing.
These quantitative implications are used in the spatial bootstrap; the
Hölder bound for Du must still be obtained from the heat integral. -/
noncomputable section
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal

/-- Interpolate a uniform bound and a bound linear in the distance. Zero
bounds and the endpoint exponents are included. -/
theorem interpolate_two_bounds {q A B r α : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hα1 : α ≤ 1) (h₁ : q ≤ A) (h₂ : q ≤ B*r) :
    q ≤ A^(1-α)*B^α*r^α := by
  by_cases hq : 0 < q
  · calc
      q = q^(1-α)*q^α := by rw [← Real.rpow_add hq]; simp
      _ ≤ A^(1-α)*(B*r)^α :=
        mul_le_mul (Real.rpow_le_rpow hq.le h₁ (by linarith))
          (Real.rpow_le_rpow hq.le h₂ hα) (by positivity) (by positivity)
      _ = _ := by rw [Real.mul_rpow hB hr]; ring
  · exact (le_of_not_gt hq).trans (by positivity)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bounded_lipschitz_holder (f : E →ᵇ F) {L : ℝ≥0}
    (hf : LipschitzWith L f) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : E) :
    ‖f x-f y‖ ≤ (2*‖f‖)^(1-α)*(L : ℝ)^α*‖x-y‖^α := by
  apply interpolate_two_bounds (by positivity) L.coe_nonneg (norm_nonneg _) hα hα1
  · simpa only [dist_eq_norm] using f.dist_le_two_norm x y
  · simpa only [dist_eq_norm] using hf.dist_le_mul x y

variable [CompleteSpace E]

/-- The value component of an actual BoundedC1 function is globally
Lipschitz with its derivative supremum norm. -/
theorem boundedC1_value_lipschitz (u : BoundedC1 E) :
    LipschitzWith ⟨‖u.val.2‖,by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg⟩ u.val.1 := by
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    (fun x => (u.property.2.2 x).differentiableAt)
  intro x
  change ‖fderiv ℝ u.val.1 x‖ ≤ ‖u.val.2‖
  rw [(u.property.2.2 x).fderiv]
  exact u.val.2.norm_coe_le_norm x

theorem boundedC1_value_holder (u : BoundedC1 E)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : E) :
    ‖u.val.1 x-u.val.1 y‖ ≤
      (2*‖u.val.1‖)^(1-α)*‖u.val.2‖^α*‖x-y‖^α :=
  bounded_lipschitz_holder u.val.1 (boundedC1_value_lipschitz u) hα hα1 x y

/-- If the actual derivative of u is globally Hölder, so is Du f(u).
The merely Lipschitz drift f is not differentiated. -/
theorem nonlinearMap_holder (f : E →ᵇ E) {L : ℝ≥0} (hLip : LipschitzWith L f)
    (u : BoundedC1 E) {α H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hDu : ∀ x y : E, ‖u.val.2 x-u.val.2 y‖ ≤ H*‖x-y‖^α) (x y : E) :
    ‖nonlinearMap f u x-nonlinearMap f u y‖ ≤
      (‖f‖*H+(L : ℝ)*‖u.val.2‖*((2*‖u.val.1‖)^(1-α)*‖u.val.2‖^α))*‖x-y‖^α := by
  calc
    _ ≤ ‖f‖*‖u.val.2 x-u.val.2 y‖+(L : ℝ)*‖u.val.2‖*‖u.val.1 x-u.val.1 y‖ :=
      nonlinearMap_spatial_difference_bound f hLip u x y
    _ ≤ ‖f‖*(H*‖x-y‖^α)+(L : ℝ)*‖u.val.2‖*
        ((2*‖u.val.1‖)^(1-α)*‖u.val.2‖^α*‖x-y‖^α) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hDu x y) (norm_nonneg f))
        (mul_le_mul_of_nonneg_left (boundedC1_value_holder u hα hα1 x y) (by positivity))
    _ = _ := by ring

#print axioms boundedC1_value_lipschitz
#print axioms nonlinearMap_holder
end KM.Analysis
