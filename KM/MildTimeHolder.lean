import KM.MildSpatialTools
import KM.GaussianHolder

/-! Quantitative time increments of the actual C1 heat integral. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal

theorem duhamel_derivative_constant_bound (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s,UniformContinuous (F s))
    {M t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (ht : 0 ≤ t) :
    ‖(duhamel d ν hν F hF t).val.2‖ ≤
      (2*(Real.sqrt (d : ℝ)/(ν : ℝ))*M)*Real.sqrt t := by
  have hb := duhamel_derivative_norm_le_lag d ν hν F hc hF hM
    (fun _ => M) continuous_const hM ht
  dsimp only at hb
  rw [intervalIntegral.integral_mul_const,invSqrt_integral ht] at hb
  convert hb using 1 <;> ring

theorem duhamel_value_constant_bound (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s,UniformContinuous (F s))
    {M t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (ht : 0 ≤ t) :
    ‖(duhamel d ν hν F hF t).val.1‖ ≤ M*t := by
  have hb := duhamel_value_norm_le_lag d ν hν F hc hF hM
    (fun _ => M) continuous_const hM ht
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t M] using hb

theorem heatC1_derivative_increment (d : ℕ) (ν h : ℝ≥0) (u : BoundedC1 (Space d))
    {α H : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 2) (hH : 0 ≤ H)
    (hDu : ∀ x y : Space d, ‖u.val.2 x-u.val.2 y‖ ≤ H*‖x-y‖^α) :
    ‖(heatC1 d ν h u).val.2-u.val.2‖ ≤
      (H*(d : ℝ)^(α/2)*(ν : ℝ)^α)*(h : ℝ)^(α/2) :=
  heat_holder_increment_scaled d ν h u.val.2 u.property.2.1 hα hα2 hH hDu

lemma sqrt_le_small_time_power {h α : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (hα1 : α ≤ 1) :
    Real.sqrt h ≤ h^(α/2) := by
  rw [Real.sqrt_eq_rpow]
  rcases hh.eq_or_lt with he | hp
  · rw [← he]
    norm_num only [Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0)]
    exact Real.rpow_nonneg (by norm_num) _
  · exact Real.rpow_le_rpow_of_exponent_ge hp hh1 (by linarith)

/-- An explicit restart identity converts the spatial Du estimate to a
time estimate. This helper is applied to the actual mild restart below. -/
theorem c1_restart_derivative_increment (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s,UniformContinuous (F s))
    (u w : BoundedC1 (Space d)) {M α H h : ℝ} (hM : ∀ s, ‖F s‖ ≤ M)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hDu : ∀ x y : Space d, ‖u.val.2 x-u.val.2 y‖ ≤ H*‖x-y‖^α)
    (hrestart : w = heatC1 d ν (Real.toNNReal h) u+duhamel d ν hν F hF h) :
    ‖w.val.2-u.val.2‖ ≤
      (H*(d : ℝ)^(α/2)*(ν : ℝ)^α+2*(Real.sqrt (d : ℝ)/(ν : ℝ))*M)*h^(α/2) := by
  have hM₀ : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  have hheat := heatC1_derivative_increment d ν (Real.toNNReal h) u hα (by linarith) hH hDu
  rw [Real.coe_toNNReal h hh] at hheat
  have hint := duhamel_derivative_constant_bound d ν hν F hc hF hM hh
  rw [hrestart]
  change ‖(heatC1 d ν (Real.toNNReal h) u).val.2+
    (duhamel d ν hν F hF h).val.2-u.val.2‖ ≤ _
  rw [show (heatC1 d ν (Real.toNNReal h) u).val.2+
    (duhamel d ν hν F hF h).val.2-u.val.2 =
    ((heatC1 d ν (Real.toNNReal h) u).val.2-u.val.2)+
    (duhamel d ν hν F hF h).val.2 by abel]
  have hnorm := norm_add_le ((heatC1 d ν (Real.toNNReal h) u).val.2-u.val.2)
    (duhamel d ν hν F hF h).val.2
  apply hnorm.trans
  apply (add_le_add hheat hint).trans
  have hp := sqrt_le_small_time_power hh hh1 hα1
  calc
    _ ≤ (H*(d : ℝ)^(α/2)*(ν : ℝ)^α)*h^(α/2)+
      (2*(Real.sqrt (d : ℝ)/(ν : ℝ))*M)*h^(α/2) := by gcongr
    _ = _ := by ring

theorem c1_restart_value_increment (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s,UniformContinuous (F s))
    (u w : BoundedC1 (Space d)) {M α H h : ℝ} (hM : ∀ s, ‖F s‖ ≤ M)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hval : ∀ x y : Space d, ‖u.val.1 x-u.val.1 y‖ ≤ H*‖x-y‖^α)
    (hrestart : w = heatC1 d ν (Real.toNNReal h) u+duhamel d ν hν F hF h) :
    ‖w.val.1-u.val.1‖ ≤
      (H*(d : ℝ)^(α/2)*(ν : ℝ)^α+M)*h^(α/2) := by
  have hM₀ : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  have hheat := heat_holder_increment_scaled d ν (Real.toNNReal h)
    u.val.1 u.property.1 hα (by linarith) hH hval
  rw [Real.coe_toNNReal h hh] at hheat
  have hint := duhamel_value_constant_bound d ν hν F hc hF hM hh
  rw [hrestart]
  change ‖(heatC1 d ν (Real.toNNReal h) u).val.1+
    (duhamel d ν hν F hF h).val.1-u.val.1‖ ≤ _
  rw [show (heatC1 d ν (Real.toNNReal h) u).val.1+
    (duhamel d ν hν F hF h).val.1-u.val.1 =
    ((heatC1 d ν (Real.toNNReal h) u).val.1-u.val.1)+
    (duhamel d ν hν F hF h).val.1 by abel]
  have hnorm := norm_add_le ((heatC1 d ν (Real.toNNReal h) u).val.1-u.val.1)
    (duhamel d ν hν F hF h).val.1
  apply hnorm.trans
  apply (add_le_add hheat hint).trans
  have hp : h ≤ h^(α/2) := by
    calc
      h ≤ Real.sqrt h := (Real.le_sqrt hh hh).mpr (by nlinarith)
      _ ≤ _ := sqrt_le_small_time_power hh hh1 hα1
  calc
    _ ≤ (H*(d : ℝ)^(α/2)*(ν : ℝ)^α)*h^(α/2)+M*h^(α/2) := by gcongr
    _ = _ := by ring

#print axioms duhamel_derivative_constant_bound
#print axioms c1_restart_derivative_increment
end KM.Analysis
