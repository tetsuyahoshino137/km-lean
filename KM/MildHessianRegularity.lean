import KM.MildHessian

/-! Uniform and near-initial-time Hessian bounds for the actual Duhamel
term, spatial Hölder continuity, and actual C² regularity. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal Topology

local instance mildRegularityHessianNormedAddCommGroup (d : ℕ) :
    NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

def duhamelHessianHolderConstant (d : ℕ) (ν : ℝ≥0) (α β H : ℝ) : ℝ :=
  (GenericSmoothing.hessianHolderConstant d α β*(ν : ℝ)^(α-β-2))*H

theorem duhamelHessianHolderConstant_nonneg (d : ℕ) (ν : ℝ≥0) (α β : ℝ)
    {H : ℝ} (hH : 0 ≤ H) : 0 ≤ duhamelHessianHolderConstant d ν α β H := by
  unfold duhamelHessianHolderConstant
  exact mul_nonneg (mul_nonneg (GenericSmoothing.hessianHolderConstant_nonneg d α β)
    (Real.rpow_nonneg ν.coe_nonneg _)) hH

theorem duhamel_hessian_holder (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M α β H t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (hβ : 0 ≤ β) (hβα : β < α)
    (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α) (ht : 0 ≤ t) (x y : Space d) :
    ‖fderiv ℝ (duhamel d ν hν F hF t).val.2 x-
      fderiv ℝ (duhamel d ν hν F hF t).val.2 y‖ ≤
      (duhamelHessianHolderConstant d ν α β H*(2*t^((α-β)/2)/(α-β)))*‖x-y‖^β := by
  have hα : 0 < α := hβ.trans_lt hβα
  rw [duhamel_hessian_eq_integral d ν hν F hc hF hM hα hα1 hH hholder ht x,
    duhamel_hessian_eq_integral d ν hν F hc hF hM hα hα1 hH hholder ht y,
    ← intervalIntegral.integral_sub
      (duhamelHessianKernel_intervalIntegrable d ν hν F hc hF hα hα1 hH hholder ht x)
      (duhamelHessianKernel_intervalIntegrable d ν hν F hc hF hα hα1 hH hholder ht y)]
  have hb := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t)
    (by linarith : -1 < -1+(α-β)/2)).const_mul
      (duhamelHessianHolderConstant d ν α β H)).mul_const (‖x-y‖^β)
  have hn := intervalIntegral.norm_integral_le_of_norm_le ht
    (Eventually.of_forall (fun r (hr : r ∈ Set.Ioc 0 t) =>
      duhamelHessianKernel_holder d ν hν F hF hα.le hα1 hβ (hβα.le.trans hα1)
        hH hholder t hr.1 x y)) hb
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    lag_hessian_power_integral (sub_pos.mpr hβα)] at hn
  exact hn

theorem duhamel_hessian_norm_le_uniform (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M α H t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (hα : 0 < α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (x : Space d) :
    ‖fderiv ℝ (duhamel d ν hν F hF t).val.2 x‖ ≤
      duhamelHessianBoundConstant d ν α H*2/α := by
  apply (duhamel_hessian_norm_le d ν hν F hc hF hM hα hα1 hH hholder ht x).trans
  have hC := duhamelHessianBoundConstant_nonneg d ν α hH
  have hp : t^(α/2) ≤ 1 := Real.rpow_le_one ht ht1 (by positivity)
  calc
    _ ≤ duhamelHessianBoundConstant d ν α H*(2*1/α) := by gcongr
    _ = _ := by ring

theorem duhamel_hessian_holder_uniform (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M α β H t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (hβ : 0 ≤ β) (hβα : β < α)
    (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (x y : Space d) :
    ‖fderiv ℝ (duhamel d ν hν F hF t).val.2 x-
      fderiv ℝ (duhamel d ν hν F hF t).val.2 y‖ ≤
      (duhamelHessianHolderConstant d ν α β H*2/(α-β))*‖x-y‖^β := by
  apply (duhamel_hessian_holder d ν hν F hc hF hM hβ hβα hα1 hH hholder ht x y).trans
  have hC := duhamelHessianHolderConstant_nonneg d ν α β hH
  have hp : t^((α-β)/2) ≤ 1 := Real.rpow_le_one ht ht1 (by linarith)
  calc
    _ ≤ (duhamelHessianHolderConstant d ν α β H*(2*1/(α-β)))*‖x-y‖^β := by
      gcongr
      linarith
    _ = _ := by ring

theorem uniformContinuous_of_global_norm_holder {E G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup G] (f : E → G) {C β : ℝ}
    (hC : 0 ≤ C) (hβ : 0 < β)
    (hh : ∀ x y, ‖f x-f y‖ ≤ C*‖x-y‖^β) : UniformContinuous f := by
  have hholder : HolderWith ⟨C,hC⟩ ⟨β,hβ.le⟩ f := by
    intro x y
    rw [edist_dist,edist_dist,← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (dist (f x) (f y)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (dist x y)^β
    rw [ENNReal.ofReal_rpow_of_nonneg (x := dist x y) dist_nonneg hβ.le,
      ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using hh x y)
  exact hholder.uniformContinuous hβ

theorem duhamel_hessian_uniformContinuous (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M α β H t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (hβ : 0 < β) (hβα : β < α)
    (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α) (ht : 0 ≤ t) :
    UniformContinuous (fderiv ℝ (duhamel d ν hν F hF t).val.2) := by
  have hC := duhamelHessianHolderConstant_nonneg d ν α β hH
  have hdiff : 0 < α-β := sub_pos.mpr hβα
  apply uniformContinuous_of_global_norm_holder _
    (C := duhamelHessianHolderConstant d ν α β H*(2*t^((α-β)/2)/(α-β)))
    (by positivity) hβ
  exact duhamel_hessian_holder d ν hν F hc hF hM hβ.le hβα hα1 hH hholder ht

/-- The stored first derivative is the actual derivative of the actual
Duhamel value; the preceding derivative theorem therefore proves C². -/
theorem duhamel_contDiff_two (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M α β H t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (hβ : 0 < β) (hβα : β < α)
    (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ s x y, ‖F s x-F s y‖ ≤ H*‖x-y‖^α) (ht : 0 ≤ t) :
    ContDiff ℝ 2 (duhamel d ν hν F hF t).val.1 := by
  have he : fderiv ℝ (duhamel d ν hν F hF t).val.1 =
      ⇑(duhamel d ν hν F hF t).val.2 := by
    funext x
    exact ((duhamel d ν hν F hF t).property.2.2 x).fderiv
  have hd : Differentiable ℝ (duhamel d ν hν F hF t).val.1 :=
    fun x => ((duhamel d ν hν F hF t).property.2.2 x).differentiableAt
  have hd₂ : Differentiable ℝ (duhamel d ν hν F hF t).val.2 :=
    fun x => (duhamel_gradient_hasFDerivAt d ν hν F hc hF hM (hβ.trans hβα)
      hα1 hH hholder ht x).differentiableAt
  have hc₂ := (duhamel_hessian_uniformContinuous d ν hν F hc hF hM
    hβ hβα hα1 hH hholder ht).continuous
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨hd,by simp,?_⟩
  rw [he,contDiff_one_iff_fderiv]
  exact ⟨hd₂,hc₂⟩

end KM.Analysis
