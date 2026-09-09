import KM.GenericHeatSmoothing
import KM.HeatSemigroup

/-! Actual second derivatives by splitting the Gaussian semigroup and
commuting a bounded first derivative with convolution. This avoids assuming
any derivative of the input or of the Lipschitz PDE drift. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.Analysis.GenericSmoothing
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local instance derivativeKernelCountability (d : ℕ) (G : Type*) [TopologicalSpace G] :
    SecondCountableTopologyEither (Space d) G := secondCountableTopologyEither_of_left _ _

/-- A bounded actual derivative may be passed through the actual probability
integral. Its codomain can itself be a space of continuous linear maps. -/
theorem convolution_hasFDerivAt_of_derivative (d : ℕ) (μ : Measure (Space d))
    [IsProbabilityMeasure μ] (φ : Space d →ᵇ F) (ψ : Space d →ᵇ (Space d →L[ℝ] F))
    (hD : ∀ x, HasFDerivAt φ (ψ x) x) (x : Space d) :
    HasFDerivAt (probabilityConvolution μ φ) (probabilityConvolution μ ψ x) x := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x z => ψ (x-z)) (bound := fun _ => ‖ψ‖) (ε := 1) (by norm_num)
  · exact Eventually.of_forall fun x =>
      (φ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact convolution_integrable μ φ x
  · exact (ψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun z x _ => ψ.norm_coe_le_norm (x-z)
  · exact integrable_const _
  · apply Eventually.of_forall
    intro z y _
    simpa using (hD (y-z)).comp y ((hasFDerivAt_id y).sub_const z)

theorem smoothedDerivativeBCF_norm_le (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ) :
    ‖smoothedDerivativeBCF d v hv φ hφ‖ ≤
      (Real.sqrt (d : ℝ)/Real.sqrt (v : ℝ))*‖φ‖ := by
  apply BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
  positivity

/-- An exact formula for the actual first derivative after splitting time. -/
theorem heat_fderiv_split (d : ℕ) (ν s t : ℝ≥0) (ht : 0 < ν^2*t)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ) :
    fderiv ℝ (probabilityConvolution (gaussianLaw d ν (s+t)) φ) =
      probabilityConvolution (gaussianLaw d ν s) (smoothedDerivativeBCF d (ν^2*t) ht φ hφ) := by
  funext x
  have hd := convolution_hasFDerivAt_of_derivative d (gaussianLaw d ν s)
    (convolutionBCF (gaussianLaw d ν t) φ hφ)
    (smoothedDerivativeBCF d (ν^2*t) ht φ hφ)
    (fun y => probabilityConvolution_hasFDerivAt d ν t ht φ y) x
  have he : probabilityConvolution (gaussianLaw d ν s)
      (convolutionBCF (gaussianLaw d ν t) φ hφ) =
      probabilityConvolution (gaussianLaw d ν (s+t)) φ :=
    funext (probabilityConvolution_semigroup ν s t φ hφ)
  rw [he] at hd
  exact hd.fderiv

/-- Positive-time existence and an exact expression for the second Fréchet
 derivative; this is a theorem about the actual derivative, not a new field. -/
theorem heat_second_hasFDerivAt (d : ℕ) (ν s t : ℝ≥0)
    (hs : 0 < ν^2*s) (ht : 0 < ν^2*t)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ) (x : Space d) :
    HasFDerivAt (fderiv ℝ (probabilityConvolution (gaussianLaw d ν (s+t)) φ))
      (smoothedDerivative d (ν^2*s) (smoothedDerivativeBCF d (ν^2*t) ht φ hφ) x) x := by
  rw [heat_fderiv_split d ν s t ht φ hφ]
  exact probabilityConvolution_hasFDerivAt d ν s hs _ x

/-- The global second-derivative bound, before choosing s=t. -/
theorem heat_second_norm_le (d : ℕ) (ν s t : ℝ≥0)
    (hs : 0 < ν^2*s) (ht : 0 < ν^2*t)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ) (x : Space d) :
    ‖fderiv ℝ (fderiv ℝ (probabilityConvolution (gaussianLaw d ν (s+t)) φ)) x‖ ≤
      (Real.sqrt (d : ℝ)/Real.sqrt ((ν^2*s : ℝ≥0) : ℝ))*
      (Real.sqrt (d : ℝ)/Real.sqrt ((ν^2*t : ℝ≥0) : ℝ))*‖φ‖ := by
  rw [(heat_second_hasFDerivAt d ν s t hs ht φ hφ x).fderiv]
  exact (smoothedDerivative_norm_le d hs _ x).trans
    ((mul_le_mul_of_nonneg_left (smoothedDerivativeBCF_norm_le d ht φ hφ)
      (by positivity)).trans_eq (by ring))

#print axioms convolution_hasFDerivAt_of_derivative
#print axioms heat_second_hasFDerivAt
#print axioms heat_second_norm_le
end KM.Analysis.GenericSmoothing
