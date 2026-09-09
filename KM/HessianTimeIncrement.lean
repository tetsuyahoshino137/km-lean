import KM.C1HessianHeat
import KM.MildHessian

/-! Restarted Hessian increments with their exact small-time exponents. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal

local instance timeHessianNorm (d : ℕ) : NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem c1_restart_hessian_increment (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s,UniformContinuous (F s))
    (u w : BoundedC1 (Space d))
    (ψ : Space d →ᵇ (Space d →L[ℝ] Space d →L[ℝ] Space d))
    (hψ : UniformContinuous ψ) (hD : ∀ x, HasFDerivAt u.val.2 (ψ x) x)
    {M α β Hf H h : ℝ} (hM : ∀ s, ‖F s‖ ≤ M)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hβ : 0 < β) (hβα : β ≤ α) (hα1 : α ≤ 1)
    (hHf : 0 ≤ Hf) (hH : 0 ≤ H)
    (hforcing : ∀ s x y, ‖F s x-F s y‖ ≤ Hf*‖x-y‖^α)
    (hholder : ∀ x y : Space d, ‖ψ x-ψ y‖ ≤ H*‖x-y‖^β)
    (hrestart : w = heatC1 d ν (Real.toNNReal h) u+duhamel d ν hν F hF h)
    (x : Space d) :
    ‖fderiv ℝ w.val.2 x-ψ x‖ ≤
      (H*(d : ℝ)^(β/2)*(ν : ℝ)^β+duhamelHessianBoundConstant d ν α Hf*2/α)*h^(β/2) := by
  have hα : 0 < α := hβ.trans_le hβα
  let G := duhamel d ν hν F hF h
  have hg : HasFDerivAt G.val.2 (fderiv ℝ G.val.2 x) x :=
    (duhamel_gradient_hasFDerivAt d ν hν F hc hF hM hα hα1 hHf hforcing hh x).differentiableAt.hasFDerivAt
  have hw : HasFDerivAt w.val.2
      (probabilityConvolution (gaussianLaw d ν (Real.toNNReal h)) ψ x+fderiv ℝ G.val.2 x) x := by
    rw [hrestart]
    exact (heatC1_gradient_hasFDerivAt d ν (Real.toNNReal h) u ψ hD x).add hg
  have ht := heatC1_hessian_increment d ν (Real.toNNReal h) u ψ hψ hD hβ.le
    (by linarith) hH hholder x
  rw [heatC1_hessian_eq d ν (Real.toNNReal h) u ψ hD x,Real.coe_toNNReal h hh] at ht
  have hi := duhamel_hessian_norm_le d ν hν F hc hF hM hα hα1 hHf hforcing hh x
  rw [hw.fderiv]
  rw [show probabilityConvolution (gaussianLaw d ν (Real.toNNReal h)) ψ x+
    fderiv ℝ G.val.2 x-ψ x =
    (probabilityConvolution (gaussianLaw d ν (Real.toNNReal h)) ψ x-ψ x)+
    fderiv ℝ G.val.2 x by abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add ht hi).trans
  have hC := duhamelHessianBoundConstant_nonneg d ν α hHf
  have hp : h^(α/2) ≤ h^(β/2) := by
    rcases hh.eq_or_lt with he | hp
    · rw [← he,Real.zero_rpow (by positivity : α/2 ≠ 0),Real.zero_rpow (by positivity : β/2 ≠ 0)]
    · exact Real.rpow_le_rpow_of_exponent_ge hp hh1 (by linarith)
  calc
    _ ≤ (H*(d : ℝ)^(β/2)*(ν : ℝ)^β)*h^(β/2)+
      duhamelHessianBoundConstant d ν α Hf*(2*h^(β/2)/α) := by gcongr
    _ = _ := by ring

#print axioms c1_restart_hessian_increment
end KM.Analysis
