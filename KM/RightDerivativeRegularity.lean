import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Continuous right derivatives determine the genuine interior derivative.
This is an analytic bridge, not an assumption of time differentiability. -/
noncomputable section
namespace KM.Analysis
open Set MeasureTheory Filter intervalIntegral
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem hasDerivAt_of_continuous_rightDerivative {v q : ℝ → F} {a b : ℝ}
    (hv : ContinuousOn v (Icc a b)) (hq : Continuous q)
    (hr : ∀ s ∈ Ioo a b,HasDerivWithinAt v (q s) (Ici s) s)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt v (q t) t := by
  have hi := integral_hasDerivAt_right (hq.intervalIntegrable a t)
    hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  apply (hi.const_add (v a)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  have hv' : ContinuousOn v (Icc a s) := hv.mono (Icc_subset_Icc_right hs.2.le)
  have heq := integral_eq_sub_of_hasDeriv_right_of_le hs.1.le hv'
    (fun r hr' => (hr r ⟨hr'.1,hr'.2.trans hs.2⟩).Ioi_of_Ici) (hq.intervalIntegrable a s)
  rw [heq,add_sub_cancel]

/-- The same argument includes both endpoints, with the derivative understood
within the closed interval. -/
theorem hasDerivWithinAt_of_continuous_rightDerivative {v q : ℝ → F} {a b : ℝ}
    (hv : ContinuousOn v (Icc a b)) (hq : Continuous q)
    (hr : ∀ s ∈ Ioo a b,HasDerivWithinAt v (q s) (Ici s) s)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt v (q t) (Icc a b) t := by
  have hi := integral_hasDerivAt_right (hq.intervalIntegrable a t)
    hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  apply (hi.const_add (v a)).hasDerivWithinAt.congr_of_mem _ ht
  intro s hs
  have hv' : ContinuousOn v (Icc a s) := hv.mono (Icc_subset_Icc_right hs.2)
  have heq := integral_eq_sub_of_hasDeriv_right_of_le hs.1 hv'
    (fun r hr' => (hr r ⟨hr'.1,hr'.2.trans_le hs.2⟩).Ioi_of_Ici) (hq.intervalIntegrable a s)
  rw [heq,add_sub_cancel]

#print axioms hasDerivAt_of_continuous_rightDerivative
#print axioms hasDerivWithinAt_of_continuous_rightDerivative
end KM.Analysis
