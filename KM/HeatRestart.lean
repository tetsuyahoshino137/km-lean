import KM.HeatLinear
import KM.VolterraIteration

/-! Restart identities for the actual heat Duhamel integral. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

def forwardKernel (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s,UniformContinuous (F s)) (t s : ℝ) :
    BoundedC1 (Space d) := duhamelKernel d ν hν F hF t (t-s)

theorem duhamel_eq_forwardIntegral (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s,UniformContinuous (F s)) (t : ℝ) :
    duhamel d ν hν F hF t = ∫ s in (0 : ℝ)..t,forwardKernel d ν hν F hF t s := by
  have h := intervalIntegral.integral_comp_sub_left (duhamelKernel d ν hν F hF t)
    t (a := 0) (b := t)
  simpa only [sub_self,sub_zero] using h.symm

theorem forwardKernel_intervalIntegrable (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s,UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (forwardKernel d ν hν F hF t) volume 0 t := by
  have h := (duhamel_intervalIntegrable d ν hν F hc hF hM ht).comp_sub_left t
  simpa only [sub_self,sub_zero] using h.symm

theorem forwardKernel_heat_past (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s,UniformContinuous (F s))
    {t h s : ℝ} (hh : 0 ≤ h) (hst : s < t) :
    forwardKernel d ν hν F hF (t+h) s =
      heatC1 d ν (Real.toNNReal h) (forwardKernel d ν hν F hF t s) := by
  have ha : 0 < t-s := sub_pos.mpr hst
  have hb : 0 < t+h-s := by linarith
  simp only [forwardKernel,duhamelKernel,dif_pos ha,dif_pos hb,sub_sub_cancel]
  rw [heatC1_positiveTimeHeatC1]
  have heq : Real.toNNReal h+Real.toNNReal (t-s) = Real.toNNReal (t+h-s) := by
    apply NNReal.eq
    simp only [NNReal.coe_add,Real.coe_toNNReal _ hh,Real.coe_toNNReal _ ha.le,
      Real.coe_toNNReal _ hb.le]
    ring
  congr 1
  exact heq.symm

theorem forwardKernel_shift (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s,UniformContinuous (F s)) (t h s : ℝ) :
    forwardKernel d ν hν F hF (t+h) (t+s) =
      forwardKernel d ν hν (fun r => F (t+r)) (fun r => hF (t+r)) h s := by
  unfold forwardKernel duhamelKernel
  rw [show t+h-(t+s) = h-s by ring]
  split_ifs with hs
  · congr 1
    · congr 1; ring
  · rfl

/-- Split the actual C1-valued Duhamel integral at an existing endpoint.
The single diagonal point in the past integral is removed by an a.e. argument. -/
theorem duhamel_restart (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s,UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    duhamel d ν hν F hF (t+h) = heatC1 d ν (Real.toNNReal h) (duhamel d ν hν F hF t) +
      duhamel d ν hν (fun r => F (t+r)) (fun r => hF (t+r)) h := by
  have htall : 0 ≤ t+h := add_nonneg ht hh
  have hi := forwardKernel_intervalIntegrable d ν hν F hc hF hM htall
  have hil : IntervalIntegrable (forwardKernel d ν hν F hF (t+h)) volume 0 t := by
    apply hi.mono_set
    rw [Set.uIcc_of_le ht,Set.uIcc_of_le htall]
    exact Set.Icc_subset_Icc le_rfl (le_add_of_nonneg_right hh)
  have hir : IntervalIntegrable (forwardKernel d ν hν F hF (t+h)) volume t (t+h) := by
    apply hi.mono_set
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hh),Set.uIcc_of_le htall]
    exact Set.Icc_subset_Icc ht le_rfl
  rw [duhamel_eq_forwardIntegral d ν hν F hF (t+h),
    ← intervalIntegral.integral_add_adjacent_intervals hil hir]
  congr 1
  · rw [duhamel_eq_forwardIntegral d ν hν F hF t,
      heatC1_intervalIntegral d ν (Real.toNNReal h) _
        (forwardKernel_intervalIntegrable d ν hν F hc hF hM ht)]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [Set.uIoc_of_le ht]
    filter_upwards [ae_mem_Ioo_restrict_Ioc t] with s hs
    exact forwardKernel_heat_past d ν hν F hF hh hs.2
  · rw [duhamel_eq_forwardIntegral]
    have hcng := intervalIntegral.integral_comp_add_left
      (f := forwardKernel d ν hν F hF (t+h)) t (a := 0) (b := h)
    simp only [add_zero] at hcng
    rw [← hcng]
    apply intervalIntegral.integral_congr
    intro s _
    exact forwardKernel_shift d ν hν F hF t h s

#print axioms duhamel_restart
end KM.Analysis
