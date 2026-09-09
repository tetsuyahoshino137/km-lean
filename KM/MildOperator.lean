import KM.HeatSmoothingEvolution
import KM.SingularKernel

/-!
# The actual C1-valued Duhamel integral

The integration variable is the lag r=t-s. The integrand at r=0 is assigned
zero; this single endpoint has Lebesgue measure zero. Positive lags use the
proved Gaussian smoothing operator. No C1 regularity of the forcing is assumed.
-/
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace KM.Analysis
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

/-- Positive-lag smoothing of a forcing family, with an arbitrary zero value
at the measure-zero singular endpoint. -/
def duhamelKernel (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    (t r : ℝ) : BoundedC1 (Space d) :=
  if hr : 0 < r then positiveTimeHeatC1 d ν (Real.toNNReal r) hν
    (Real.toNNReal_pos.mpr hr) (F (t-r)) (hF (t-r)) else 0

/-- The C1-valued Bochner integral, whose integrability is proved below. -/
def duhamel (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    (t : ℝ) : BoundedC1 (Space d) := ∫ r in (0 : ℝ)..t, duhamelKernel d ν hν F hF t r

theorem duhamelKernel_continuousOn (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    (t : ℝ) : ContinuousOn (duhamelKernel d ν hν F hF t) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict]
  let q : Set.Ioi (0 : ℝ) → PositiveHeatTime × ℝ := fun r =>
    (⟨Real.toNNReal r.val,Real.toNNReal_pos.mpr r.property⟩,t-r.val)
  have hq : Continuous q := by
    apply Continuous.prodMk
    · exact (continuous_real_toNNReal.comp continuous_subtype_val).subtype_mk _
    · exact continuous_const.sub continuous_subtype_val
  have h := (positiveTimeHeatC1_jointly_continuous d ν hν F hc hF).comp hq
  convert h using 1
  funext r
  have hr : 0 < (r : ℝ) := r.property
  simp [duhamelKernel,q,hr]

/-- The precise lag singularity in the maximum norm of the C1 pair. -/
theorem duhamelKernel_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (t r : ℝ) :
    ‖duhamelKernel d ν hν F hF t r‖ ≤
      (1+(Real.sqrt (d : ℝ)/(ν : ℝ))*(Real.sqrt r)⁻¹)*M := by
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  unfold duhamelKernel
  split_ifs with hr
  · have h := positiveTimeHeatC1_norm_le d ν (Real.toNNReal r) hν
      (Real.toNNReal_pos.mpr hr) (F (t-r)) (hF (t-r))
    have hn : ‖positiveTimeHeatC1 d ν (Real.toNNReal r) hν
        (Real.toNNReal_pos.mpr hr) (F (t-r)) (hF (t-r))‖ ≤
      c1Norm (Space d) (positiveTimeHeatC1 d ν (Real.toNNReal r) hν
        (Real.toNNReal_pos.mpr hr) (F (t-r)) (hF (t-r))) := by
      rw [boundedC1_norm]
      apply max_le_add_of_nonneg <;> rw [BoundedContinuousFunction.norm_def] <;> exact dist_nonneg
    apply hn.trans (h.trans ?_)
    rw [Real.coe_toNNReal r hr.le]
    have heq : 1+Real.sqrt (d : ℝ)/((ν : ℝ)*Real.sqrt r) =
        1+(Real.sqrt (d : ℝ)/(ν : ℝ))*(Real.sqrt r)⁻¹ := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hM (t-r)) (by positivity)
  · rw [norm_zero]
    positivity

theorem invSqrt_intervalIntegrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun r : ℝ => (Real.sqrt r)⁻¹) volume 0 t := by
  apply (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
    (by norm_num : -1 < -(1/2 : ℝ))).congr
  intro r hr
  rw [Set.uIoc_of_le ht] at hr
  dsimp only
  rw [Real.rpow_neg hr.1.le,Real.sqrt_eq_rpow]

theorem invSqrt_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, (Real.sqrt r)⁻¹) = 2*Real.sqrt t := by
  have h := singular_sqrt_integral ht
  rw [intervalIntegral.integral_comp_sub_left (f := fun r : ℝ => (Real.sqrt r)⁻¹) t] at h
  simpa only [sub_self,sub_zero] using h

/-- The singular bound is integrable up to the endpoint, with the source's
T+2 C_d sqrt(T)/ν factor. -/
theorem duhamel_bound_intervalIntegrable (d : ℕ) (ν : ℝ≥0) (M : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun r : ℝ => (1+(Real.sqrt (d : ℝ)/(ν : ℝ))*(Real.sqrt r)⁻¹)*M)
      volume 0 T :=
  ((intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 T).add ((invSqrt_intervalIntegrable hT).const_mul
    (Real.sqrt (d : ℝ)/(ν : ℝ)))).mul_const M

theorem duhamel_bound_integral (d : ℕ) (ν : ℝ≥0) (M : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, (1+(Real.sqrt (d : ℝ)/(ν : ℝ))*(Real.sqrt r)⁻¹)*M) =
      (t+2*(Real.sqrt (d : ℝ)/(ν : ℝ))*Real.sqrt t)*M := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add intervalIntegrable_const
      ((invSqrt_intervalIntegrable ht).const_mul (Real.sqrt (d : ℝ)/(ν : ℝ))),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,invSqrt_integral ht]
  simp only [sub_zero,smul_eq_mul,mul_one]
  ring

theorem duhamelKernel_integrableOn (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (t : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (duhamelKernel d ν hν F hF t) (Set.Ioc 0 T) := by
  letI mildSecondCountableEither : SecondCountableTopologyEither ℝ (BoundedC1 (Space d)) :=
    secondCountableTopologyEither_of_left _ _
  have hm : AEStronglyMeasurable (duhamelKernel d ν hν F hF t)
      (volume.restrict (Set.Ioc 0 T)) :=
    ((duhamelKernel_continuousOn d ν hν F hc hF t).mono
      (Set.Ioc_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioc
  apply (duhamel_bound_intervalIntegrable d ν M hT).1.mono' hm
  exact ae_of_all _ (duhamelKernel_norm_le d ν hν F hF hM t)

theorem duhamel_intervalIntegrable (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (duhamelKernel d ν hν F hF t) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact duhamelKernel_integrableOn d ν hν F hc hF hM t ht

theorem duhamel_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖duhamel d ν hν F hF t‖ ≤ (t+2*(Real.sqrt (d : ℝ)/(ν : ℝ))*Real.sqrt t)*M := by
  apply (intervalIntegral.norm_integral_le_of_norm_le ht
    (ae_of_all _ (fun r _ => duhamelKernel_norm_le d ν hν F hF hM t r))
    (duhamel_bound_intervalIntegrable d ν M ht)).trans_eq
  exact duhamel_bound_integral d ν M ht

theorem duhamelKernel_continuous_time (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    (r : ℝ) : Continuous (fun t => duhamelKernel d ν hν F hF t r) := by
  by_cases hr : 0 < r
  · simp only [duhamelKernel, dif_pos hr]
    exact positiveTimeHeatC1_continuous_family d ν (Real.toNNReal r) hν
      (Real.toNNReal_pos.mpr hr) (fun t => F (t-r))
      (hc.comp (continuous_id.sub continuous_const)) (fun t => hF (t-r))
  · simp only [duhamelKernel, dif_neg hr]
    exact continuous_const

/-- The moving-endpoint indicator is continuous in time except at the one
lag equal to the current endpoint. This exceptional lag has measure zero. -/
theorem truncated_duhamelKernel_continuousAt (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {t r : ℝ} (hr : 0 < r) (hne : r ≠ t) :
    ContinuousAt (fun q : ℝ => (Set.Ioc 0 q).indicator (duhamelKernel d ν hν F hF q) r) t := by
  rcases lt_or_gt_of_ne hne with hrt | htr
  · apply (duhamelKernel_continuous_time d ν hν F hc hF r).continuousAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hrt] with q hq
    exact Set.indicator_of_mem (show r ∈ Set.Ioc 0 q from ⟨hr,hq.le⟩) _
  · apply (continuousAt_const (y := (0 : BoundedC1 (Space d)))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds htr] with q hq
    exact Set.indicator_of_notMem (fun h => (not_le_of_gt hq) h.2) _

/-- A fixed-domain dominated integral proves continuity even when the upper
integration endpoint moves across a lag. The singularity is dominated by the
proved integrable inverse square root. -/
theorem truncated_duhamel_continuous (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (fun t : ℝ => ∫ r in Set.Ioc 0 T,
      (Set.Ioc 0 t).indicator (duhamelKernel d ν hν F hF t) r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated
    (bound := fun r : ℝ => (1+(Real.sqrt (d : ℝ)/(ν : ℝ))*(Real.sqrt r)⁻¹)*M)
  · exact Eventually.of_forall (fun q =>
      ((duhamelKernel_integrableOn d ν hν F hc hF hM q hT).indicator
        measurableSet_Ioc).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro q
    exact ae_of_all _ (fun r => (norm_indicator_le_norm_self _ _).trans
      (duhamelKernel_norm_le d ν hν F hF hM q r))
  · exact (duhamel_bound_intervalIntegrable d ν M hT).1
  · have hn : ∀ᵐ r : ℝ ∂volume, r ≠ t := by
      simp only [ae_iff, not_not, Set.setOf_eq_eq_singleton, measure_singleton]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T)),
      ae_restrict_of_ae hn] with r hr hne
    exact truncated_duhamelKernel_continuousAt d ν hν F hc hF hr.1 hne

theorem duhamel_eq_truncated (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    duhamel d ν hν F hF t = ∫ r in Set.Ioc 0 T,
      (Set.Ioc 0 t).indicator (duhamelKernel d ν hν F hF t) r := by
  rw [duhamel, intervalIntegral.integral_of_le ht, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (show Set.Ioc 0 t ⊆ Set.Ioc 0 T from
      fun _ h => ⟨h.1,h.2.trans htT⟩)]

/-- The actual C1-valued Duhamel integral is continuous on every finite
nonnegative time interval, including time zero. -/
theorem duhamel_continuousOn (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (duhamel d ν hν F hF) (Set.Icc 0 T) := by
  apply (truncated_duhamel_continuous d ν hν F hc hF hM hT).continuousOn.congr
  intro t ht
  exact duhamel_eq_truncated d ν hν F hF ht.1 ht.2

theorem duhamelKernel_dist_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F G : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    (hG : ∀ s, UniformContinuous (G s)) {M : ℝ} (hM : ∀ s, dist (F s) (G s) ≤ M)
    (t r : ℝ) : dist (duhamelKernel d ν hν F hF t r) (duhamelKernel d ν hν G hG t r) ≤
      (1+(Real.sqrt (d : ℝ)/(ν : ℝ))*(Real.sqrt r)⁻¹)*M := by
  have hM0 : 0 ≤ M := dist_nonneg.trans (hM 0)
  by_cases hr : 0 < r
  · simp only [duhamelKernel,dif_pos hr]
    apply (positiveTimeHeatC1_dist_le d ν (Real.toNNReal r) hν
      (Real.toNNReal_pos.mpr hr) (F (t-r)) (G (t-r)) (hF (t-r)) (hG (t-r))).trans
    rw [Real.coe_toNNReal r hr.le]
    have heq : 1+Real.sqrt (d : ℝ)/((ν : ℝ)*Real.sqrt r) =
        1+(Real.sqrt (d : ℝ)/(ν : ℝ))*(Real.sqrt r)⁻¹ := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hM (t-r)) (by positivity)
  · simp only [duhamelKernel,dif_neg hr,dist_self]
    positivity

/-- A sup-distance bound on the actual forcing is propagated through the
actual Duhamel integral, with the same explicit singular integral factor. -/
theorem duhamel_dist_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F G : ℝ → Space d →ᵇ Space d) (hcF : Continuous F) (hcG : Continuous G)
    (hF : ∀ s, UniformContinuous (F s)) (hG : ∀ s, UniformContinuous (G s))
    {MF MG M : ℝ} (hMF : ∀ s, ‖F s‖ ≤ MF) (hMG : ∀ s, ‖G s‖ ≤ MG)
    (hM : ∀ s, dist (F s) (G s) ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    dist (duhamel d ν hν F hF t) (duhamel d ν hν G hG t) ≤
      (t+2*(Real.sqrt (d : ℝ)/(ν : ℝ))*Real.sqrt t)*M := by
  rw [dist_eq_norm,duhamel,duhamel,← intervalIntegral.integral_sub
    (duhamel_intervalIntegrable d ν hν F hcF hF hMF ht)
    (duhamel_intervalIntegrable d ν hν G hcG hG hMG ht)]
  apply (intervalIntegral.norm_integral_le_of_norm_le ht
    (ae_of_all _ (fun r _ => ?_)) (duhamel_bound_intervalIntegrable d ν M ht)).trans_eq
  · exact duhamel_bound_integral d ν M ht
  · rw [← dist_eq_norm]
    exact duhamelKernel_dist_le d ν hν F G hF hG hM t r

/-- Continuous linear extraction of the actual value function from a C1 pair. -/
def c1ValueCLM (d : ℕ) : BoundedC1 (Space d) →L[ℝ] (Space d →ᵇ Space d) where
  toFun u := u.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val

/-- The C1-valued integral has exactly the ordinary heat-convolution integral
as its value component. Thus membership in C1 is about the intended function. -/
theorem duhamel_value_lag (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (duhamel d ν hν F hF t).val.1 = ∫ r in (0 : ℝ)..t,
      convolutionBCF (gaussianLaw d ν (Real.toNNReal r)) (F (t-r)) (hF (t-r)) := by
  change c1ValueCLM d (∫ r in (0 : ℝ)..t,duhamelKernel d ν hν F hF t r) = _
  rw [← (c1ValueCLM d).intervalIntegral_comp_comm
    (duhamel_intervalIntegrable d ν hν F hc hF hM ht)]
  apply intervalIntegral.integral_congr_ae
  apply ae_of_all
  intro r hr
  rw [Set.uIoc_of_le ht] at hr
  simp only [duhamelKernel,dif_pos hr.1,c1ValueCLM,ContinuousLinearMap.coe_mk,
    LinearMap.coe_mk,AddHom.coe_mk]
  rfl

/-- Change from the lag r to the paper's forcing time s. -/
theorem duhamel_value (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (duhamel d ν hν F hF t).val.1 = ∫ s in (0 : ℝ)..t,
      convolutionBCF (gaussianLaw d ν (Real.toNNReal (t-s))) (F s) (hF s) := by
  rw [duhamel_value_lag d ν hν F hc hF hM ht]
  have hchange := intervalIntegral.integral_comp_sub_left
    (f := fun r : ℝ => convolutionBCF (gaussianLaw d ν (Real.toNNReal r)) (F (t-r)) (hF (t-r)))
    t (a := 0) (b := t)
  simp only [sub_self,sub_zero] at hchange
  rw [← hchange]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [show t-(t-s) = s by ring]

/-- Extend the actual nonlinear forcing from its compact time interval by
endpoint projection, without changing it on the interval. -/
def extendedForcing (d : ℕ) (f : Space d →ᵇ Space d) {L : ℝ≥0}
    (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T) (u : C1Path (E := Space d) T)
    (s : ℝ) : Space d →ᵇ Space d :=
  forcingPath f hLip u (Set.projIcc 0 T hT s)

@[simp] theorem extendedForcing_at_mem (d : ℕ) (f : Space d →ᵇ Space d) {L : ℝ≥0}
    (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T) (u : C1Path (E := Space d) T)
    (s : Set.Icc (0 : ℝ) T) : extendedForcing d f hLip hT u s.val = nonlinearMap f (u s) := by
  unfold extendedForcing
  rw [Set.projIcc_of_mem hT s.property]
  rfl

theorem extendedForcing_continuous (d : ℕ) (f : Space d →ᵇ Space d) {L : ℝ≥0}
    (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T) (u : C1Path (E := Space d) T) :
    Continuous (extendedForcing d f hLip hT u) :=
  (forcingPath f hLip u).continuous.comp continuous_projIcc

theorem extendedForcing_uniformContinuous (d : ℕ) (f : Space d →ᵇ Space d) {L : ℝ≥0}
    (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T) (u : C1Path (E := Space d) T)
    (s : ℝ) : UniformContinuous (extendedForcing d f hLip hT u s) :=
  nonlinearMap_uniformContinuous f hLip (u (Set.projIcc 0 T hT s))

theorem extendedForcing_bound (d : ℕ) (f : Space d →ᵇ Space d) {L : ℝ≥0}
    (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T) (u : C1Path (E := Space d) T)
    (s : ℝ) : ‖extendedForcing d f hLip hT u s‖ ≤ ‖forcingPath f hLip u‖ :=
  (forcingPath f hLip u).norm_coe_le_norm (Set.projIcc 0 T hT s)

/-- The actual nonlinear Duhamel term for every continuous C1 path. -/
def nonlinearDuhamel (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν) (f : Space d →ᵇ Space d)
    {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) (t : ℝ) : BoundedC1 (Space d) :=
  duhamel d ν hν (extendedForcing d f hLip hT u)
    (extendedForcing_uniformContinuous d f hLip hT u) t

theorem nonlinearDuhamel_intervalIntegrable (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (duhamelKernel d ν hν (extendedForcing d f hLip hT u)
      (extendedForcing_uniformContinuous d f hLip hT u) t) volume 0 t :=
  duhamel_intervalIntegrable d ν hν _ (extendedForcing_continuous d f hLip hT u) _
    (extendedForcing_bound d f hLip hT u) ht

theorem nonlinearDuhamel_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) {t : ℝ} (ht : 0 ≤ t) :
    ‖nonlinearDuhamel d ν hν f hLip hT u t‖ ≤
      (t+2*(Real.sqrt (d : ℝ)/(ν : ℝ))*Real.sqrt t)*‖forcingPath f hLip u‖ :=
  duhamel_norm_le d ν hν _ _ (extendedForcing_bound d f hLip hT u) ht

/-- The nonlinear Duhamel map lands in the actual complete path space. -/
def nonlinearDuhamelPath (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν) (f : Space d →ᵇ Space d)
    {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) : C1Path (E := Space d) T where
  toFun t := nonlinearDuhamel d ν hν f hLip hT u t.val
  continuous_toFun := (continuousOn_iff_continuous_restrict.mp
    (duhamel_continuousOn d ν hν _ (extendedForcing_continuous d f hLip hT u) _
      (extendedForcing_bound d f hLip hT u) hT))

@[simp] theorem nonlinearDuhamel_zero (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) : nonlinearDuhamel d ν hν f hLip hT u 0 = 0 := by
  simp [nonlinearDuhamel,duhamel]

/-- On the original time interval the endpoint extension disappears: the
value is precisely integral P_(t-s) N(u(s)), with N(u)=Du[f(u)]. -/
theorem nonlinearDuhamel_value (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) {t : ℝ} (ht : 0 ≤ t) :
    (nonlinearDuhamel d ν hν f hLip hT u t).val.1 = ∫ s in (0 : ℝ)..t,
      convolutionBCF (gaussianLaw d ν (Real.toNNReal (t-s)))
        (nonlinearMap f (u (Set.projIcc 0 T hT s)))
        (nonlinearMap_uniformContinuous f hLip (u (Set.projIcc 0 T hT s))) :=
  duhamel_value d ν hν _ (extendedForcing_continuous d f hLip hT u) _
    (extendedForcing_bound d f hLip hT u) ht

#print axioms duhamel_dist_le
#print axioms duhamel_continuousOn
#print axioms duhamel_value
#print axioms nonlinearDuhamelPath
#print axioms nonlinearDuhamel_value
#print axioms duhamel_intervalIntegrable
#print axioms nonlinearDuhamel_intervalIntegrable
#print axioms nonlinearDuhamel_norm_le
end KM.Analysis
