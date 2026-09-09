import KM.DerivativeHolder

/-! Global Hölder bounds for the actual heat gradient and Hessian. The
constants depend only on the dimension and exponents; variance and the input
norm/seminorm remain explicit. -/
noncomputable section
set_option maxHeartbeats 500000

set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis.GenericSmoothing
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local instance holderTripleNorm (d : ℕ) :
    Norm (Space d →L[ℝ] Space d →L[ℝ] Space d →L[ℝ] F) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := Space d) (F := Space d →L[ℝ] Space d →L[ℝ] F) (σ₁₂ := RingHom.id ℝ)

def secondHolderConstant (d : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (d : ℝ)*(d : ℝ)^((1+α)/2)*(2 : ℝ)^((2-α)/2)
def thirdHolderConstant (d : ℕ) (α : ℝ) : ℝ :=
  (d : ℝ)*(d : ℝ)^((1+α)/2)*(3 : ℝ)^((3-α)/2)
def hessianHolderConstant (d : ℕ) (α β : ℝ) : ℝ :=
  (2*secondHolderConstant d α)^(1-β)*(thirdHolderConstant d α)^β

theorem secondHolderConstant_nonneg (d : ℕ) (α : ℝ) : 0 ≤ secondHolderConstant d α := by
  unfold secondHolderConstant
  positivity
theorem thirdHolderConstant_nonneg (d : ℕ) (α : ℝ) : 0 ≤ thirdHolderConstant d α := by
  unfold thirdHolderConstant
  positivity
theorem hessianHolderConstant_nonneg (d : ℕ) (α β : ℝ) :
    0 ≤ hessianHolderConstant d α β := by
  unfold hessianHolderConstant
  exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) (secondHolderConstant_nonneg d α)) _)
    (Real.rpow_nonneg (thirdHolderConstant_nonneg d α) _)

/-- This is the spatial Hessian estimate whose singularity is integrable
when β<α. It holds on the entire Euclidean space. -/
theorem heat_hessian_holder_variance (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α β H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) (x y : Space d) :
    ‖fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ)) x-
      fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ)) y‖ ≤
      (hessianHolderConstant d α β*H)*(v : ℝ)^(-1+(α-β)/2)*‖x-y‖^β := by
  have hd : Differentiable ℝ
      (fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ))) := by
    intro z
    have hp : 0 < (1 : ℝ≥0)^2*(v/3) := by positivity
    have he : v/3+v/3+v/3 = v := by ring
    have hh := heat_third_hasFDerivAt d 1 (v/3) (v/3) (v/3) hp hp hp φ hφ z
    rw [he] at hh
    exact hh.differentiableAt
  have h₀ : ∀ z, ‖fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ)) z‖ ≤
      secondHolderConstant d α*H*(v : ℝ)^((α-2)/2) := by
    intro z
    exact (heat_second_holder_variance d hv φ hφ hα hα1 hH hholder z).trans_eq (by
      unfold secondHolderConstant
      ring)
  have h₁ : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ
      (probabilityConvolution (gaussianLaw d 1 v) φ))) z‖ ≤
      thirdHolderConstant d α*H*(v : ℝ)^((α-3)/2) := by
    intro z
    exact (heat_third_holder_variance d hv φ hφ hα hα1 hH hholder z).trans_eq (by
      unfold thirdHolderConstant
      ring)
  -- Keep the operator-valued interpolation specialization separate from its
  -- bound arguments. A single application repeatedly normalizes the nested
  -- continuous-linear-map norm instances during elaboration.
  have hfun := @function_holder_of_scaled_derivative_bounds
    (Space d) (Space d →L[ℝ] Space d →L[ℝ] F) _ _ _ _
  have hfun₂ := @hfun
    (fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ))) hd
  have hfun₃ := hfun₂
    (C₀ := secondHolderConstant d α) (C₁ := thirdHolderConstant d α)
    (H := H) (v := (v : ℝ)) (β := β) (a := (α-2)/2) (b := (α-3)/2)
    (secondHolderConstant_nonneg d α) (thirdHolderConstant_nonneg d α) hH
    (by exact_mod_cast hv) hβ hβ1
  have hfun₄ := hfun₃ h₀
  have hh := hfun₄ h₁ x y
  have he : ((α-2)/2)*(1-β)+((α-3)/2)*β = -1+(α-β)/2 := by ring
  rw [he] at hh
  exact hh

/-- The first heat-gradient Hölder estimate, from the actual bounded-input
first and second derivative bounds. -/
theorem heat_gradient_holder_variance (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : Space d) :
    ‖fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ) x-
      fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ) y‖ ≤
      (((2*Real.sqrt (d : ℝ))^(1-α)*(2*(d : ℝ))^α)*‖φ‖)*
        (v : ℝ)^(-(1+α)/2)*‖x-y‖^α := by
  have hp : 0 < (1 : ℝ≥0)^2*(v/2) := by simpa using half_pos hv
  have hd : Differentiable ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ)) := by
    intro z
    have hh := heat_second_hasFDerivAt d 1 (v/2) (v/2) hp hp φ hφ z
    rw [add_halves] at hh
    exact hh.differentiableAt
  have h₀ : ∀ z, ‖fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ) z‖ ≤
      Real.sqrt (d : ℝ)*‖φ‖*(v : ℝ)^(-(1/2 : ℝ)) := by
    intro z
    rw [(probabilityConvolution_hasFDerivAt d 1 v (by simpa using hv) φ z).fderiv]
    simp only [one_pow,one_mul]
    apply (smoothedDerivative_norm_le d hv φ z).trans_eq
    rw [Real.rpow_neg v.coe_nonneg,← Real.sqrt_eq_rpow]
    ring
  have h₁ : ∀ z, ‖fderiv ℝ (fderiv ℝ
      (probabilityConvolution (gaussianLaw d 1 v) φ)) z‖ ≤
      (2*(d : ℝ))*‖φ‖*(v : ℝ)^(-1 : ℝ) := by
    intro z
    have hh := heat_second_norm_le d 1 (v/2) (v/2) hp hp φ hφ z
    simp only [add_halves,one_pow,one_mul,NNReal.coe_div,NNReal.coe_ofNat] at hh
    apply hh.trans_eq
    rw [Real.rpow_neg_one]
    have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
    have hs : (Real.sqrt ((v : ℝ)/2))^2 = (v : ℝ)/2 := Real.sq_sqrt (by positivity)
    have hd : (Real.sqrt (d : ℝ))^2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < (v : ℝ)/2),hvR.ne']
    rw [hs,hd]
    ring
  have hh := function_holder_of_scaled_derivative_bounds _ hd
    (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2*(d : ℝ)) (norm_nonneg φ)
    (by exact_mod_cast hv) hα hα1 h₀ h₁ x y
  have he : (-(1/2 : ℝ))*(1-α)+(-1)*α = -(1+α)/2 := by ring
  rw [he] at hh
  exact hh

#print axioms heat_gradient_holder_variance
#print axioms heat_hessian_holder_variance
end KM.Analysis.GenericSmoothing
