import KM.HeatSecondDerivative
import KM.GaussianHolder

/-! The cancellation estimate for a Hölder input under the actual Gaussian
kernel. Only its first derivative is needed; higher derivatives are obtained
subsequently by splitting the semigroup. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.Analysis.GenericSmoothing
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Constants have zero smoothed derivative. This proves the required
kernel cancellation from the actual probability integral. -/
theorem smoothedDerivative_const (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (c : F) (x : Space d) :
    smoothedDerivative d v (BoundedContinuousFunction.const (Space d) c) x = 0 := by
  have h := probabilityConvolution_hasFDerivAt d 1 v (by simpa using hv)
    (BoundedContinuousFunction.const (Space d) c) x
  have he : probabilityConvolution (gaussianLaw d 1 v)
      (BoundedContinuousFunction.const (Space d) c) = (fun _ => c) := by
    funext y
    simp [probabilityConvolution]
  rw [he] at h
  simpa only [one_pow,one_mul] using h.unique (hasFDerivAt_const c x)

/-- An exact compensated integral: subtraction of φ(x) is justified by
kernel cancellation, not inserted as an unproved identity. -/
theorem smoothedDerivative_compensated (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (x : Space d) :
    smoothedDerivative d v φ x = ∫ z,
      (gaussianDensityDerivative d v z).smulRight (φ (x-z)-φ x) ∂coordinateVolume d := by
  have hc := smoothedDerivative_const d hv (φ x) x
  calc
    _ = smoothedDerivative d v φ x-
        smoothedDerivative d v (BoundedContinuousFunction.const (Space d) (φ x)) x := by rw [hc,sub_zero]
    _ = _ := by
      rw [smoothedDerivative,smoothedDerivative,
        ← integral_sub (derivativeIntegrand_integrable d hv φ x)
          (derivativeIntegrand_integrable d hv (BoundedContinuousFunction.const (Space d) (φ x)) x)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      ext y
      simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,
        BoundedContinuousFunction.const_apply,smul_sub]

/-- The first derivative gains α powers of Gaussian scale for an α-Hölder
input, with a fully computed constant. Global in the base point x. -/
theorem smoothedDerivative_holder_norm_le (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) {α H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) (x : Space d) :
    ‖smoothedDerivative d v φ x‖ ≤
      (H/(v : ℝ))*((d : ℝ)*(v : ℝ))^((1+α)/2) := by
  have hv₁ : 0 < (1 : ℝ≥0)^2*v := by simpa using hv
  have hi : Integrable (fun z : Space d => gaussianDensity d v z*‖z‖^(1+α))
      (coordinateVolume d) := by
    have hi := (gaussianLaw_integrable_iff_weighted d 1 v hv₁
      (fun z : Space d => ‖z‖^(1+α))).mp
        (gaussianLaw_integrable_norm_rpow d 1 v (by linarith) (by linarith))
    simpa only [one_pow,one_mul,smul_eq_mul] using hi
  rw [smoothedDerivative_compensated d hv]
  calc
    _ ≤ ∫ z : Space d, (H/(v : ℝ))*(gaussianDensity d v z*‖z‖^(1+α))
        ∂coordinateVolume d := by
      apply norm_integral_le_of_norm_le (hi.const_mul (H/(v : ℝ)))
      apply Eventually.of_forall
      intro z
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc
        _ ≤ ‖gaussianDensityDerivative d v z‖*(H*‖z‖^α) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [sub_sub_cancel_left,norm_neg] using hholder (x-z) x
        _ = _ := by
          rw [gaussianDensityDerivative_norm]
          have hp : ‖z‖^(1+α) = ‖z‖*‖z‖^α := by
            by_cases hz : ‖z‖ = 0
            · rw [hz,Real.zero_rpow (by linarith : 1+α ≠ 0),zero_mul]
            · rw [Real.rpow_add (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)),Real.rpow_one]
          rw [hp]
          ring
    _ = (H/(v : ℝ))*(∫ z : Space d, ‖z‖^(1+α) ∂gaussianLaw d 1 v) := by
      rw [integral_const_mul,gaussianLaw_integral_eq_weighted d 1 v hv₁]
      simp only [one_pow,one_mul,smul_eq_mul]
    _ ≤ _ := by
      have hj := gaussianLaw_fractional_moment_bound d 1 v
        (by linarith : 0 ≤ 1+α) (by linarith : 1+α ≤ 2)
      simp only [NNReal.coe_one,one_pow,mul_one] at hj
      exact mul_le_mul_of_nonneg_left hj (by positivity)

theorem smoothedDerivativeBCF_holder_norm_le (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) :
    ‖smoothedDerivativeBCF d v hv φ hφ‖ ≤
      (H/(v : ℝ))*((d : ℝ)*(v : ℝ))^((1+α)/2) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  exact smoothedDerivative_holder_norm_le d hv φ hα hα1 hH hholder x

#print axioms smoothedDerivative_compensated
#print axioms smoothedDerivative_holder_norm_le
end KM.Analysis.GenericSmoothing
