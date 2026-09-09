import KM.HolderInterpolation
import KM.HeatVarianceEstimates

/-! Interpolation of consecutive actual derivatives, keeping their common
input constant and their time powers separate. -/
noncomputable section
namespace KM.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem function_holder_of_derivative_bounds (f : E → F) (hf : Differentiable ℝ f)
    {M₀ M₁ β : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (h₀ : ∀ x, ‖f x‖ ≤ M₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) (x y : E) :
    ‖f x-f y‖ ≤ (2*M₀)^(1-β)*M₁^β*‖x-y‖^β := by
  have hl : ‖f x-f y‖ ≤ M₁*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x) (fun x _ => h₁ x)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
  apply interpolate_two_bounds (by positivity) hM₁ (norm_nonneg _) hβ hβ1 _ hl
  exact (norm_sub_le (f x) (f y)).trans ((add_le_add (h₀ x) (h₀ y)).trans_eq (by ring))

lemma interpolate_variance_constants {C₀ C₁ H v β : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hH : 0 ≤ H) (hv : 0 < v)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (a b : ℝ) :
    (2*(C₀*H*v^a))^(1-β)*(C₁*H*v^b)^β =
      ((2*C₀)^(1-β)*C₁^β)*H*v^(a*(1-β)+b*β) := by
  have hl : (2*(C₀*H*v^a))^(1-β) =
      (2*C₀)^(1-β)*H^(1-β)*v^(a*(1-β)) := by
    rw [show 2*(C₀*H*v^a) = (2*C₀)*H*v^a by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hv.le a),
      Real.mul_rpow (by positivity) hH,← Real.rpow_mul hv.le]
  have hr : (C₁*H*v^b)^β = C₁^β*H^β*v^(b*β) := by
    rw [Real.mul_rpow (mul_nonneg hC₁ hH) (Real.rpow_nonneg hv.le b),
      Real.mul_rpow hC₁ hH,← Real.rpow_mul hv.le]
  have hHpow : H^(1-β)*H^β = H := by
    rw [← Real.rpow_add_of_nonneg hH (by linarith) hβ]
    simp
  rw [hl,hr]
  calc
    _ = ((2*C₀)^(1-β)*C₁^β)*(H^(1-β)*H^β)*
        (v^(a*(1-β))*v^(b*β)) := by ring
    _ = _ := by rw [hHpow,← Real.rpow_add hv]

/-- A common Hölder input constant survives interpolation linearly; it is
not absorbed into a time- or input-dependent unspecified constant. -/
theorem function_holder_of_scaled_derivative_bounds (f : E → F) (hf : Differentiable ℝ f)
    {C₀ C₁ H v β a b : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hH : 0 ≤ H)
    (hv : 0 < v) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (h₀ : ∀ x, ‖f x‖ ≤ C₀*H*v^a) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁*H*v^b)
    (x y : E) :
    ‖f x-f y‖ ≤ (((2*C₀)^(1-β)*C₁^β)*H)*
      v^(a*(1-β)+b*β)*‖x-y‖^β := by
  have hh := function_holder_of_derivative_bounds f hf (by positivity) (by positivity)
    hβ hβ1 h₀ h₁ x y
  rw [interpolate_variance_constants hC₀ hC₁ hH hv hβ hβ1] at hh
  exact hh

#print axioms function_holder_of_scaled_derivative_bounds
end KM.Analysis
