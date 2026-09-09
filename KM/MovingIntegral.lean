import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A moving-parameter integral on a shrinking interval: joint continuity is
sufficient; no derivative of the forcing or the kernel at positive lag is assumed. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace KM.Analysis
open MeasureTheory Filter Set
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem movingIntegral_hasDerivAt_zero (G : ℝ × ℝ → F) (hG : Continuous G) :
    HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, G (t,s)) (G (0,0)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x := (0,0))) (ε/2) (by positivity)
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, dist t 0 < δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)
  filter_upwards [he,self_mem_nhdsWithin (s := {0}ᶜ) (a := 0)] with t ht htn
  have ht0 : t ≠ 0 := htn
  have hi : IntervalIntegrable (fun r : ℝ => G (t,t*r)) volume 0 1 :=
    (hG.comp (continuous_const.prodMk (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have heq : slope (fun t : ℝ => ∫ s in (0 : ℝ)..t, G (t,s)) 0 t =
      ∫ r in (0 : ℝ)..1, G (t,t*r) := by
    simp only [slope_def_module,intervalIntegral.integral_same,sub_zero]
    simpa only [mul_zero,mul_one] using
      (intervalIntegral.integral_comp_mul_left (fun s => G (t,s)) (a := 0) (b := 1) (c := t) ht0).symm
  rw [heq,dist_eq_norm]
  have hbound : ∀ r ∈ Set.uIoc (0 : ℝ) 1, ‖G (t,t*r)-G (0,0)‖ ≤ ε/2 := by
    intro r hr
    have hr' : r ∈ Ioc (0 : ℝ) 1 := by simpa using hr
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hd
    rw [Prod.dist_eq,dist_zero_right,dist_zero_right]
    rw [dist_zero_right] at ht
    apply max_lt ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hr'.1]
    exact (mul_le_of_le_one_right (abs_nonneg t) hr'.2).trans_lt ht
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hc : (∫ r in (0 : ℝ)..1, G (t,t*r))-G (0,0) =
      ∫ r in (0 : ℝ)..1, G (t,t*r)-G (0,0) := by
    rw [intervalIntegral.integral_sub hi (intervalIntegrable_const)]
    simp
  rw [hc]
  exact (by simpa using hn : ‖∫ r in (0 : ℝ)..1, G (t,t*r)-G (0,0)‖ ≤ ε/2).trans_lt (by linarith)

#print axioms movingIntegral_hasDerivAt_zero
end KM.Analysis
