import KM.MildSpatialTools
import KM.HeatTimePowers
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Actual second derivatives of the positive-lag Duhamel kernel, including
measurability in lag and the integrable Hölder-input bound. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal Topology

local instance mildHessianNormedAddCommGroup (d : ℕ) :
    NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

def duhamelHessianKernel (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    (t r : ℝ) (x : Space d) : Space d →L[ℝ] Space d →L[ℝ] Space d :=
  fderiv ℝ (duhamelKernel d ν hν F hF t r).val.2 x

theorem duhamelKernel_derivative_eq (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ⇑(duhamelKernel d ν hν F hF t r).val.2 =
      fderiv ℝ (probabilityConvolution (gaussianLaw d ν (Real.toNNReal r)) (F (t-r))) := by
  funext x
  simp only [duhamelKernel,dif_pos hr]
  exact ((positiveTimeHeatC1 d ν (Real.toNNReal r) hν
    (Real.toNNReal_pos.mpr hr) (F (t-r)) (hF (t-r))).property.2.2 x).fderiv.symm

theorem duhamelHessianKernel_eq (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    (t : ℝ) {r : ℝ} (hr : 0 < r) (x : Space d) :
    duhamelHessianKernel d ν hν F hF t r x =
      fderiv ℝ (fderiv ℝ
        (probabilityConvolution (gaussianLaw d ν (Real.toNNReal r)) (F (t-r)))) x := by
  unfold duhamelHessianKernel
  rw [duhamelKernel_derivative_eq d ν hν F hF t hr]

theorem duhamelKernel_derivative_hasFDerivAt (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    (t : ℝ) {r : ℝ} (hr : 0 < r) (x : Space d) :
    HasFDerivAt (duhamelKernel d ν hν F hF t r).val.2
      (duhamelHessianKernel d ν hν F hF t r x) x := by
  rw [duhamelHessianKernel_eq d ν hν F hF t hr,
    duhamelKernel_derivative_eq d ν hν F hF t hr]
  have hp : 0 < ν^2*(Real.toNNReal r/2) := by
    have : 0 < Real.toNNReal r := Real.toNNReal_pos.mpr hr
    positivity
  have hh := GenericSmoothing.heat_second_hasFDerivAt d ν
    (Real.toNNReal r/2) (Real.toNNReal r/2) hp hp (F (t-r)) (hF (t-r)) x
  rw [add_halves] at hh
  exact hh.differentiableAt.hasFDerivAt

def duhamelHessianBoundConstant (d : ℕ) (ν : ℝ≥0) (α H : ℝ) : ℝ :=
  (GenericSmoothing.secondHolderConstant d α*(ν : ℝ)^(α-2))*H

theorem duhamelHessianBoundConstant_nonneg (d : ℕ) (ν : ℝ≥0) (α : ℝ)
    {H : ℝ} (hH : 0 ≤ H) : 0 ≤ duhamelHessianBoundConstant d ν α H := by
  unfold duhamelHessianBoundConstant
  exact mul_nonneg (mul_nonneg (GenericSmoothing.secondHolderConstant_nonneg d α)
    (Real.rpow_nonneg ν.coe_nonneg _)) hH

theorem duhamelHessianKernel_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    {α H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α)
    (t : ℝ) {r : ℝ} (hr : 0 < r) (x : Space d) :
    ‖duhamelHessianKernel d ν hν F hF t r x‖ ≤
      duhamelHessianBoundConstant d ν α H*r^(-1+α/2) := by
  rw [duhamelHessianKernel_eq d ν hν F hF t hr,
    GenericSmoothing.gaussianLaw_variance d ν (Real.toNNReal r)]
  have hv : 0 < ν^2*Real.toNNReal r := by
    have : 0 < Real.toNNReal r := Real.toNNReal_pos.mpr hr
    positivity
  have hh := GenericSmoothing.heat_second_holder_variance d hv
    (F (t-r)) (hF (t-r)) hα hα1 hH (hholder (t-r)) x
  rw [GenericSmoothing.variance_time_power,Real.coe_toNNReal r hr.le] at hh
  have he : 2*((α-2)/2) = α-2 := by ring
  rw [he,show (α-2)/2 = -1+α/2 by ring] at hh
  apply hh.trans_eq
  unfold duhamelHessianBoundConstant GenericSmoothing.secondHolderConstant
  ring

theorem duhamelHessianKernel_holder (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hF : ∀ s, UniformContinuous (F s))
    {α β H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hH : 0 ≤ H) (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α)
    (t : ℝ) {r : ℝ} (hr : 0 < r) (x y : Space d) :
    ‖duhamelHessianKernel d ν hν F hF t r x-
      duhamelHessianKernel d ν hν F hF t r y‖ ≤
      ((GenericSmoothing.hessianHolderConstant d α β*(ν : ℝ)^(α-β-2))*H)*
        r^(-1+(α-β)/2)*‖x-y‖^β := by
  rw [duhamelHessianKernel_eq d ν hν F hF t hr,
    duhamelHessianKernel_eq d ν hν F hF t hr]
  have hh := GenericSmoothing.heat_hessian_holder_time d ν (Real.toNNReal r)
    hν (Real.toNNReal_pos.mpr hr) (F (t-r)) (hF (t-r))
    hα hα1 hβ hβ1 hH (hholder (t-r)) x y
  rwa [Real.coe_toNNReal r hr.le] at hh

/-- Only continuity of the forcing in the BCF norm is used for lag
measurability. Differentiating in space adds no time regularity premise. -/
theorem duhamelHessianKernel_aestronglyMeasurable (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    (t : ℝ) (x : Space d) :
    AEStronglyMeasurable (fun r => duhamelHessianKernel d ν hν F hF t r x)
      (volume.restrict (Set.Ioi 0)) := by
  let G : Set.Ioi (0 : ℝ) → Space d →ᵇ (Space d →L[ℝ] Space d) :=
    fun r => (duhamelKernel d ν hν F hF t r.val).val.2
  have hG : Continuous G := (c1DerivativeCLM d).continuous.comp
    (continuousOn_iff_continuous_restrict.mp (duhamelKernel_continuousOn d ν hν F hc hF t))
  have hj : Continuous (fun p : Set.Ioi (0 : ℝ) × Space d => G p.1 p.2) :=
    BoundedContinuousFunction.continuous_eval.comp ((hG.comp continuous_fst).prodMk continuous_snd)
  have hm := measurable_fderiv_with_param ℝ (f := fun r : Set.Ioi (0 : ℝ) => ⇑(G r)) hj
  have hx : Measurable (fun r : Set.Ioi (0 : ℝ) =>
      duhamelHessianKernel d ν hν F hF t r.val x) :=
    hm.comp (measurable_id.prodMk measurable_const)
  exact (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi hx).aestronglyMeasurable

theorem duhamelHessianKernel_intervalIntegrable (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {α H : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α)
    {t : ℝ} (ht : 0 ≤ t) (x : Space d) :
    IntervalIntegrable (fun r => duhamelHessianKernel d ν hν F hF t r x) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hm := (duhamelHessianKernel_aestronglyMeasurable d ν hν F hc hF t x).mono_measure
    (Measure.restrict_mono_set volume (Set.Ioc_subset_Ioi_self (a := (0 : ℝ)) (b := t)))
  have hb := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t)
    (by linarith : -1 < -1+α/2)).const_mul (duhamelHessianBoundConstant d ν α H)
  apply hb.1.mono' hm
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
  exact duhamelHessianKernel_norm_le d ν hν F hF hα.le hα1 hH hholder t hr.1 x

end KM.Analysis
