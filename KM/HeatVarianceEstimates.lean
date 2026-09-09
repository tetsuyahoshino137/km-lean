import KM.HeatScaling

/-! The first three actual derivatives at variance v, with explicit powers
v^((α-j)/2) and constants independent of v. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.Analysis.GenericSmoothing
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local instance varianceTripleNorm (d : ℕ) :
    Norm (Space d →L[ℝ] Space d →L[ℝ] Space d →L[ℝ] F) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := Space d) (F := Space d →L[ℝ] Space d →L[ℝ] F) (σ₁₂ := RingHom.id ℝ)

theorem heat_first_holder_variance (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) {α H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) (x : Space d) :
    ‖fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ) x‖ ≤
      (H*(d : ℝ)^((1+α)/2))*(v : ℝ)^((α-1)/2) := by
  rw [(probabilityConvolution_hasFDerivAt d 1 v (by simpa using hv) φ x).fderiv]
  simp only [one_pow,one_mul]
  exact (smoothedDerivative_holder_norm_le d hv φ hα hα1 hH hholder x).trans_eq
    (holder_first_scale d (by exact_mod_cast hv) H α)

theorem heat_second_holder_variance (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) (x : Space d) :
    ‖fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ)) x‖ ≤
      ((Real.sqrt (d : ℝ)*H*(d : ℝ)^((1+α)/2))*(2 : ℝ)^((2-α)/2))*
        (v : ℝ)^((α-2)/2) := by
  have hp : 0 < (1 : ℝ≥0)^2*(v/2) := by simpa using (half_pos hv)
  have hh := heat_second_holder_norm_le d 1 (v/2) (v/2) hp hp φ hφ hα hα1 hH hholder x
  simp only [add_halves,one_pow,one_mul,NNReal.coe_div,NNReal.coe_ofNat] at hh
  rw [holder_second_scale d (by positivity) H α,
    split_variance_power (by exact_mod_cast hv) (by norm_num : (0 : ℝ) < 2)] at hh
  have he : -((α-2)/2) = (2-α)/2 := by ring
  rwa [he] at hh

theorem heat_third_holder_variance (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) (x : Space d) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d 1 v) φ))) x‖ ≤
      (((d : ℝ)*H*(d : ℝ)^((1+α)/2))*(3 : ℝ)^((3-α)/2))*
        (v : ℝ)^((α-3)/2) := by
  have hp : 0 < (1 : ℝ≥0)^2*(v/3) := by positivity
  have hh := heat_third_holder_norm_le d 1 (v/3) (v/3) (v/3) hp hp hp φ hφ hα hα1 hH hholder x
  have heq : v/3+v/3+v/3 = v := by ring
  simp only [heq,one_pow,one_mul,NNReal.coe_div,NNReal.coe_ofNat] at hh
  rw [holder_third_scale d (by positivity) H α,
    split_variance_power (by exact_mod_cast hv) (by norm_num : (0 : ℝ) < 3)] at hh
  have he : -((α-3)/2) = (3-α)/2 := by ring
  rwa [he] at hh

#print axioms heat_first_holder_variance
#print axioms heat_second_holder_variance
#print axioms heat_third_holder_variance
end KM.Analysis.GenericSmoothing
