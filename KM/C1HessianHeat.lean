import KM.MildSpatialTools
import KM.HeatSecondDerivative
import KM.GaussianHolder

/-! Actual Hessians commute with heat convolution, including zero time.
This is the initial-data and restarted-interval part of the Hessian bootstrap. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal

local instance c1HessianNorm (d : ℕ) : NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem heatC1_gradient_hasFDerivAt (d : ℕ) (ν t : ℝ≥0) (u : BoundedC1 (Space d))
    (ψ : Space d →ᵇ (Space d →L[ℝ] Space d →L[ℝ] Space d))
    (hD : ∀ x, HasFDerivAt u.val.2 (ψ x) x) (x : Space d) :
    HasFDerivAt (heatC1 d ν t u).val.2 (probabilityConvolution (gaussianLaw d ν t) ψ x) x :=
  GenericSmoothing.convolution_hasFDerivAt_of_derivative d (gaussianLaw d ν t) u.val.2 ψ hD x

theorem heatC1_hessian_eq (d : ℕ) (ν t : ℝ≥0) (u : BoundedC1 (Space d))
    (ψ : Space d →ᵇ (Space d →L[ℝ] Space d →L[ℝ] Space d))
    (hD : ∀ x, HasFDerivAt u.val.2 (ψ x) x) (x : Space d) :
    fderiv ℝ (heatC1 d ν t u).val.2 x = probabilityConvolution (gaussianLaw d ν t) ψ x :=
  (heatC1_gradient_hasFDerivAt d ν t u ψ hD x).fderiv

theorem heatC1_hessian_norm_le (d : ℕ) (ν t : ℝ≥0) (u : BoundedC1 (Space d))
    (ψ : Space d →ᵇ (Space d →L[ℝ] Space d →L[ℝ] Space d))
    (hD : ∀ x, HasFDerivAt u.val.2 (ψ x) x) (x : Space d) :
    ‖fderiv ℝ (heatC1 d ν t u).val.2 x‖ ≤ ‖ψ‖ := by
  rw [heatC1_hessian_eq d ν t u ψ hD x]
  exact convolution_norm_le (gaussianLaw d ν t) ψ x

theorem heatC1_hessian_holder (d : ℕ) (ν t : ℝ≥0) (u : BoundedC1 (Space d))
    (ψ : Space d →ᵇ (Space d →L[ℝ] Space d →L[ℝ] Space d))
    (hD : ∀ x, HasFDerivAt u.val.2 (ψ x) x)
    {α H : ℝ} (hholder : ∀ x y : Space d, ‖ψ x-ψ y‖ ≤ H*‖x-y‖^α) (x y : Space d) :
    ‖fderiv ℝ (heatC1 d ν t u).val.2 x-fderiv ℝ (heatC1 d ν t u).val.2 y‖ ≤ H*‖x-y‖^α := by
  rw [heatC1_hessian_eq d ν t u ψ hD x,heatC1_hessian_eq d ν t u ψ hD y]
  exact probabilityConvolution_holder d (gaussianLaw d ν t) ψ hholder x y

theorem heatC1_hessian_increment (d : ℕ) (ν t : ℝ≥0) (u : BoundedC1 (Space d))
    (ψ : Space d →ᵇ (Space d →L[ℝ] Space d →L[ℝ] Space d))
    (hψ : UniformContinuous ψ) (hD : ∀ x, HasFDerivAt u.val.2 (ψ x) x)
    {α H : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 2) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖ψ x-ψ y‖ ≤ H*‖x-y‖^α) (x : Space d) :
    ‖fderiv ℝ (heatC1 d ν t u).val.2 x-ψ x‖ ≤
      (H*(d : ℝ)^(α/2)*(ν : ℝ)^α)*(t : ℝ)^(α/2) := by
  rw [heatC1_hessian_eq d ν t u ψ hD x]
  have hh := heat_holder_increment_scaled d ν t ψ hψ hα hα2 hH hholder
  exact ((convolutionBCF (gaussianLaw d ν t) ψ hψ-ψ).norm_coe_le_norm x).trans hh

theorem boundedC1_contDiff_two_of_hessian (d : ℕ) (u : BoundedC1 (Space d))
    (ψ : Space d → Space d →L[ℝ] Space d →L[ℝ] Space d)
    (hψ : Continuous ψ) (hD : ∀ x, HasFDerivAt u.val.2 (ψ x) x) :
    ContDiff ℝ 2 u.val.1 := by
  have h₁ : ContDiff ℝ 1 u.val.2 :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨ψ,hψ,hD⟩
  exact (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr ⟨u.val.2,h₁,u.property.2.2⟩

#print axioms heatC1_gradient_hasFDerivAt
#print axioms heatC1_hessian_increment
end KM.Analysis
