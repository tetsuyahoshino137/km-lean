import KM.HeatHolderSmoothing

/-! Second- and third-derivative bounds for Hölder inputs. The proof splits
positive time and uses only the already differentiated Gaussian integral.
These are exactly the derivative orders needed by the paper's bootstrap. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis.GenericSmoothing
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local instance tripleDerivativeNorm (d : ℕ) :
    Norm (Space d →L[ℝ] Space d →L[ℝ] Space d →L[ℝ] F) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := Space d) (F := Space d →L[ℝ] Space d →L[ℝ] F) (σ₁₂ := RingHom.id ℝ)

/-- The actual first-derivative BCF is uniformly continuous. -/
theorem smoothedDerivativeBCF_uniformContinuous (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ) :
    UniformContinuous (smoothedDerivativeBCF d v hv φ hφ) :=
  smoothedDerivative_uniformContinuous d hv φ hφ

theorem heat_second_holder_norm_le (d : ℕ) (ν s t : ℝ≥0)
    (hs : 0 < ν^2*s) (ht : 0 < ν^2*t)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) (x : Space d) :
    ‖fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d ν (s+t)) φ)) x‖ ≤
      (Real.sqrt (d : ℝ)/Real.sqrt ((ν^2*s : ℝ≥0) : ℝ))*
      (H/((ν^2*t : ℝ≥0) : ℝ))*
      ((d : ℝ)*((ν^2*t : ℝ≥0) : ℝ))^((1+α)/2) := by
  rw [(heat_second_hasFDerivAt d ν s t hs ht φ hφ x).fderiv]
  exact (smoothedDerivative_norm_le d hs _ x).trans
    ((mul_le_mul_of_nonneg_left
      (smoothedDerivativeBCF_holder_norm_le d ht φ hφ hα hα1 hH hholder)
      (by positivity)).trans_eq (by ring))

/-- The third derivative of the actual convolution exists at every point. -/
theorem heat_third_hasFDerivAt (d : ℕ) (ν s t r : ℝ≥0)
    (hs : 0 < ν^2*s) (ht : 0 < ν^2*t) (hr : 0 < ν^2*r)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ) (x : Space d) :
    HasFDerivAt
      (fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d ν (s+t+r)) φ)))
      (smoothedDerivative d (ν^2*s)
        (smoothedDerivativeBCF d (ν^2*t) ht
          (smoothedDerivativeBCF d (ν^2*r) hr φ hφ)
          (smoothedDerivativeBCF_uniformContinuous d hr φ hφ)) x) x := by
  rw [heat_fderiv_split d ν (s+t) r hr φ hφ]
  exact heat_second_hasFDerivAt d ν s t hs ht _
    (smoothedDerivativeBCF_uniformContinuous d hr φ hφ) x

theorem heat_third_holder_norm_le (d : ℕ) (ν s t r : ℝ≥0)
    (hs : 0 < ν^2*s) (ht : 0 < ν^2*t) (hr : 0 < ν^2*r)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) (x : Space d) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ
      (probabilityConvolution (gaussianLaw d ν (s+t+r)) φ))) x‖ ≤
      (Real.sqrt (d : ℝ)/Real.sqrt ((ν^2*s : ℝ≥0) : ℝ))*
      (Real.sqrt (d : ℝ)/Real.sqrt ((ν^2*t : ℝ≥0) : ℝ))*
      (H/((ν^2*r : ℝ≥0) : ℝ))*
      ((d : ℝ)*((ν^2*r : ℝ≥0) : ℝ))^((1+α)/2) := by
  rw [heat_fderiv_split d ν (s+t) r hr φ hφ]
  exact (heat_second_norm_le d ν s t hs ht _
    (smoothedDerivativeBCF_uniformContinuous d hr φ hφ) x).trans
    ((mul_le_mul_of_nonneg_left
      (smoothedDerivativeBCF_holder_norm_le d hr φ hφ hα hα1 hH hholder)
      (by positivity)).trans_eq (by ring))

#print axioms heat_third_hasFDerivAt
#print axioms heat_second_holder_norm_le
#print axioms heat_third_holder_norm_le
end KM.Analysis.GenericSmoothing
