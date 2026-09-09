import KM.HeatHolderEstimates

/-! Variance v=ν²t and the exact time powers used in the parabolic integrals. -/
noncomputable section
namespace KM.Analysis.GenericSmoothing
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem gaussianLaw_variance (d : ℕ) (ν t : ℝ≥0) :
    gaussianLaw d ν t = gaussianLaw d 1 (ν^2*t) := by
  simp [gaussianLaw]

lemma variance_time_power (ν t : ℝ≥0) (e : ℝ) :
    ((ν^2*t : ℝ≥0) : ℝ)^e = (ν : ℝ)^(2*e)*(t : ℝ)^e := by
  rw [NNReal.coe_mul,NNReal.coe_pow,Real.mul_rpow (sq_nonneg _) t.coe_nonneg,
    ← Real.rpow_natCast_mul ν.coe_nonneg 2 e]
  rfl

def gradientHolderConstant (d : ℕ) (ν : ℝ≥0) (α : ℝ) : ℝ :=
  ((2*Real.sqrt (d : ℝ))^(1-α)*(2*(d : ℝ))^α)*(ν : ℝ)^(-(1+α))

theorem gradientHolderConstant_nonneg (d : ℕ) (ν : ℝ≥0) (α : ℝ) :
    0 ≤ gradientHolderConstant d ν α := by
  unfold gradientHolderConstant
  positivity

theorem heat_gradient_holder_time (d : ℕ) (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : Space d) :
    ‖fderiv ℝ (probabilityConvolution (gaussianLaw d ν t) φ) x-
      fderiv ℝ (probabilityConvolution (gaussianLaw d ν t) φ) y‖ ≤
      (gradientHolderConstant d ν α*‖φ‖)*(t : ℝ)^(-(1+α)/2)*‖x-y‖^α := by
  rw [gaussianLaw_variance d ν t]
  have hh := heat_gradient_holder_variance d (v := ν^2*t) (by positivity) φ hφ hα hα1 x y
  rw [variance_time_power] at hh
  have he : 2*(-(1+α)/2) = -(1+α) := by ring
  rw [he] at hh
  apply hh.trans_eq
  unfold gradientHolderConstant
  ring

theorem heat_hessian_holder_time (d : ℕ) (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α β H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) (x y : Space d) :
    ‖fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d ν t) φ)) x-
      fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d ν t) φ)) y‖ ≤
      ((hessianHolderConstant d α β*(ν : ℝ)^(α-β-2))*H)*
        (t : ℝ)^(-1+(α-β)/2)*‖x-y‖^β := by
  rw [gaussianLaw_variance d ν t]
  have hh := heat_hessian_holder_variance d (v := ν^2*t) (by positivity) φ hφ
    hα hα1 hβ hβ1 hH hholder x y
  rw [variance_time_power] at hh
  have he : 2*(-1+(α-β)/2) = α-β-2 := by ring
  rw [he] at hh
  apply hh.trans_eq
  ring

/-- Direct interface with the actual C1-valued positive-lag kernel. -/
theorem positiveTimeHeatC1_derivative_holder (d : ℕ) (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t)
    (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x y : Space d) :
    ‖(positiveTimeHeatC1 d ν t hν ht φ hφ).val.2 x-
      (positiveTimeHeatC1 d ν t hν ht φ hφ).val.2 y‖ ≤
      (gradientHolderConstant d ν α*‖φ‖)*(t : ℝ)^(-(1+α)/2)*‖x-y‖^α := by
  have he (z : Space d) : (positiveTimeHeatC1 d ν t hν ht φ hφ).val.2 z =
      fderiv ℝ (probabilityConvolution (gaussianLaw d ν t) φ) z :=
    ((positiveTimeHeatC1 d ν t hν ht φ hφ).property.2.2 z).fderiv.symm
  rw [he x,he y]
  exact heat_gradient_holder_time d ν t hν ht φ hφ hα hα1 x y

#print axioms heat_gradient_holder_time
#print axioms heat_hessian_holder_time
#print axioms positiveTimeHeatC1_derivative_holder
end KM.Analysis.GenericSmoothing
