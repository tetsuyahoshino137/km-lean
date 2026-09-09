import Mathlib

/-! Actual integrals of the weak singularities in the parabolic bootstrap.
No heat-derivative or PDE bound is assumed to be proved by this module. -/
noncomputable section
namespace KM.Analysis
open MeasureTheory intervalIntegral
open scoped Topology

theorem singular_power_integral {q : ℝ} (hq : -1 < q) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, (t-s) ^ q) = t ^ (q+1)/(q+1) := by
  rw [integral_comp_sub_left (f := fun x : ℝ => x^q) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl hq), Real.zero_rpow (by linarith : q+1 ≠ 0), sub_zero]

theorem singular_sqrt_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹) = 2 * Real.sqrt t := by
  have heq : (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹) =
      ∫ s in (0 : ℝ)..t, (t-s)^(-(1/2 : ℝ)) := by
    apply integral_congr
    intro s hs
    have hs' : 0 ≤ t-s := by
      rw [Set.uIcc_of_le ht] at hs
      linarith [hs.2]
    change (Real.sqrt (t-s))⁻¹ = (t-s)^(-(1/2 : ℝ))
    rw [Real.rpow_neg hs', Real.sqrt_eq_rpow]
  rw [heq, singular_power_integral (by norm_num : -1 < -(1/2 : ℝ))]
  norm_num only [neg_add_cancel_left, show -(1/2 : ℝ)+1 = 1/2 by norm_num]
  rw [← Real.sqrt_eq_rpow]
  ring

theorem heat_gradient_holder_integral {α t : ℝ} (hα : α < 1) :
    (∫ s in (0 : ℝ)..t, (t-s)^(-(1+α)/2)) =
      2 * t ^ ((1-α)/2) / (1-α) := by
  rw [singular_power_integral (by linarith : -1 < -(1+α)/2)]
  rw [show -(1+α)/2+1 = (1-α)/2 by ring]
  field_simp

theorem heat_hessian_holder_integral {α β t : ℝ} (hβα : β < α) :
    (∫ s in (0 : ℝ)..t, (t-s)^(-1+(α-β)/2)) =
      2 * t ^ ((α-β)/2) / (α-β) := by
  rw [singular_power_integral (by linarith : -1 < -1+(α-β)/2)]
  rw [show -1+(α-β)/2+1 = (α-β)/2 by ring]
  field_simp

/-- The local Lipschitz factor tends to zero, with all analytic data fixed. -/
theorem parabolic_factor_tendsto_zero (C ν B L R : ℝ) :
    Filter.Tendsto (fun T : ℝ => (T+2*C*Real.sqrt T/ν)*(B+L*R))
      (nhds 0) (nhds 0) := by
  have hc : Continuous (fun T : ℝ => (T+2*C*Real.sqrt T/ν)*(B+L*R)) := by fun_prop
  simpa using hc.tendsto 0

#print axioms singular_sqrt_integral
#print axioms heat_hessian_holder_integral
end KM.Analysis
