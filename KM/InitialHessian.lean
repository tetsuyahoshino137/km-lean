import KM.C1HessianHeat
import KM.MildForcingHolder

/-! The actual Hessian of the paper's smooth compact initial datum, with
bounded uniformly continuous values and global Hölder estimates. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal ContDiff

local instance initialHessianNorm (d : ℕ) : NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem initial_hessian_data (d : ℕ) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ ψ : Space d →ᵇ (Space d →L[ℝ] Space d →L[ℝ] Space d),
      UniformContinuous ψ ∧ (∀ x, HasFDerivAt u₀.val.2 (ψ x) x) ∧
      ∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ x y : Space d, ‖ψ x-ψ y‖ ≤ H₀*‖x-y‖^β := by
  have he : (u₀.val.2 : Space d → Space d →L[ℝ] Space d) = fderiv ℝ u₀.val.1 := by
    funext x
    exact (u₀.property.2.2 x).fderiv.symm
  have hds : ContDiff ℝ ∞ (u₀.val.2 : Space d → Space d →L[ℝ] Space d) := by
    rw [he]
    exact hsmooth.fderiv_right (m := ∞) (by simp)
  have hdc : HasCompactSupport (u₀.val.2 : Space d → Space d →L[ℝ] Space d) := by
    rw [he]
    exact hcompact.fderiv (𝕜 := ℝ)
  have hhs : ContDiff ℝ ∞ (fderiv ℝ u₀.val.2) := hds.fderiv_right (m := ∞) (by simp)
  have hhc : HasCompactSupport (fderiv ℝ u₀.val.2) := hdc.fderiv (𝕜 := ℝ)
  obtain ⟨M,hM,hb⟩ := compact_support_global_bound hhc hhs.continuous
  let ψ : Space d →ᵇ (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hhs.continuous M hb
  have hψ : UniformContinuous ψ := hhc.uniformContinuous_of_continuous hhs.continuous
  obtain ⟨L,hL,hLip⟩ := smooth_compact_lipschitz hhs hhc
  refine ⟨ψ,hψ,?_,(2*‖ψ‖)^(1-β)*(L : ℝ)^β,by positivity,?_⟩
  · intro x
    exact (hds.differentiable (by simp) x).hasFDerivAt
  · exact bounded_lipschitz_holder ψ hLip hβ hβ1

#print axioms initial_hessian_data
end KM.Analysis
