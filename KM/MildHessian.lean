import KM.MildHessianKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual Duhamel gradient is differentiable in space. The derivative
is the Bochner integral of the actual Hessian kernels; measurability and
integrable domination follow from continuous forcing and spatial Hölder
regularity, rather than being supplied as assumptions. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal Topology

local instance mildIntegralHessianNormedAddCommGroup (d : ℕ) :
    NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

def c1DerivativeEvalCLM (d : ℕ) (x : Space d) :
    BoundedC1 (Space d) →L[ℝ] (Space d →L[ℝ] Space d) :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (c1DerivativeCLM d)

theorem duhamel_gradient_eval_integral (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (ht : 0 ≤ t) (x : Space d) :
    (duhamel d ν hν F hF t).val.2 x =
      ∫ r in (0 : ℝ)..t, (duhamelKernel d ν hν F hF t r).val.2 x := by
  exact ((c1DerivativeEvalCLM d x).intervalIntegral_comp_comm
    (duhamel_intervalIntegrable d ν hν F hc hF hM ht)).symm

theorem duhamel_gradient_eval_intervalIntegrable (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (ht : 0 ≤ t) (x : Space d) :
    IntervalIntegrable (fun r => (duhamelKernel d ν hν F hF t r).val.2 x) volume 0 t := by
  have hi := duhamel_intervalIntegrable d ν hν F hc hF hM ht
  exact ⟨(c1DerivativeEvalCLM d x).integrable_comp hi.1,
    (c1DerivativeEvalCLM d x).integrable_comp hi.2⟩

/-- A single radius works for every lag: the Hessian bound is global in x.
The singular endpoint is excluded by the actual restricted Lebesgue measure. -/
theorem duhamel_gradient_hasFDerivAt (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M α H t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (hα : 0 < α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α) (ht : 0 ≤ t) (x : Space d) :
    HasFDerivAt (duhamel d ν hν F hF t).val.2
      (∫ r in (0 : ℝ)..t, duhamelHessianKernel d ν hν F hF t r x) x := by
  have he : ⇑(duhamel d ν hν F hF t).val.2 =
      (fun y => ∫ r in (0 : ℝ)..t, (duhamelKernel d ν hν F hF t r).val.2 y) :=
    funext (duhamel_gradient_eval_integral d ν hν F hc hF hM ht)
  rw [he]
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F' := fun y r => duhamelHessianKernel d ν hν F hF t r y)
    (bound := fun r => duhamelHessianBoundConstant d ν α H*r^(-1+α/2))
    (ε := 1) (by norm_num)
  · apply Eventually.of_forall
    intro y
    rw [Set.uIoc_of_le ht]
    exact (duhamel_gradient_eval_intervalIntegrable d ν hν F hc hF hM ht y).1.aestronglyMeasurable
  · exact duhamel_gradient_eval_intervalIntegrable d ν hν F hc hF hM ht x
  · rw [Set.uIoc_of_le ht]
    exact (duhamelHessianKernel_intervalIntegrable d ν hν F hc hF hα hα1 hH hholder ht x).1.aestronglyMeasurable
  · rw [Set.uIoc_of_le ht]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    intro y _
    exact duhamelHessianKernel_norm_le d ν hν F hF hα.le hα1 hH hholder t hr.1 y
  · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -1+α/2)).const_mul _
  · rw [Set.uIoc_of_le ht]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    intro y _
    exact duhamelKernel_derivative_hasFDerivAt d ν hν F hF t hr.1 y

theorem duhamel_hessian_eq_integral (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M α H t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (hα : 0 < α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α) (ht : 0 ≤ t) (x : Space d) :
    fderiv ℝ (duhamel d ν hν F hF t).val.2 x =
      ∫ r in (0 : ℝ)..t, duhamelHessianKernel d ν hν F hF t r x :=
  (duhamel_gradient_hasFDerivAt d ν hν F hc hF hM hα hα1 hH hholder ht x).fderiv

lemma lag_hessian_power_integral {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    (∫ r in (0 : ℝ)..t, r^(-1+γ/2)) = 2*t^(γ/2)/γ := by
  rw [integral_rpow (Or.inl (by linarith : -1 < -1+γ/2)),
    Real.zero_rpow (by linarith : -1+γ/2+1 ≠ 0),sub_zero]
  rw [show -1+γ/2+1 = γ/2 by ring]
  field_simp

/-- The factor t^(α/2) is retained, so the Hessian contribution vanishes
at the initial endpoint and can be used on every restarted interval. -/
theorem duhamel_hessian_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M α H t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (hα : 0 < α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α) (ht : 0 ≤ t) (x : Space d) :
    ‖fderiv ℝ (duhamel d ν hν F hF t).val.2 x‖ ≤
      duhamelHessianBoundConstant d ν α H*(2*t^(α/2)/α) := by
  rw [duhamel_hessian_eq_integral d ν hν F hc hF hM hα hα1 hH hholder ht x]
  have hb := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t)
    (by linarith : -1 < -1+α/2)).const_mul (duhamelHessianBoundConstant d ν α H)
  have hn := intervalIntegral.norm_integral_le_of_norm_le ht
    (Eventually.of_forall (fun r (hr : r ∈ Set.Ioc 0 t) =>
      duhamelHessianKernel_norm_le d ν hν F hF hα.le hα1 hH hholder t hr.1 x)) hb
  rw [intervalIntegral.integral_const_mul,lag_hessian_power_integral hα] at hn
  exact hn

end KM.Analysis
