import KM.HeatKernel
import KM.BoundedC1

/-! Actual probability convolution on bounded uniformly C1 functions.
This proves preservation and contraction, not the singular smoothing bound. -/
noncomputable section
namespace KM.Analysis
open MeasureTheory Filter
open scoped BoundedContinuousFunction Topology NNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]
variable (μ : Measure E) [IsProbabilityMeasure μ]

def probabilityConvolution (f : E →ᵇ F) (x : E) : F := ∫ z, f (x-z) ∂μ

theorem convolution_integrable (f : E →ᵇ F) (x : E) :
    Integrable (fun z => f (x-z)) μ := by
  apply (integrable_const ‖f‖).mono'
    (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact Eventually.of_forall fun z => f.norm_coe_le_norm (x-z)

theorem convolution_norm_le (f : E →ᵇ F) (x : E) :
    ‖probabilityConvolution μ f x‖ ≤ ‖f‖ := by
  simpa [probabilityConvolution] using norm_integral_le_of_norm_le_const
    (μ := μ) (Eventually.of_forall fun z => f.norm_coe_le_norm (x-z))

theorem convolution_uniformContinuous (f : E →ᵇ F) (hf : UniformContinuous f) :
    UniformContinuous (probabilityConvolution μ f) := by
  rw [Metric.uniformContinuous_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := hf (ε/2) (by positivity)
  refine ⟨δ,hδ,fun {x y} hxy => ?_⟩
  rw [dist_eq_norm, probabilityConvolution, probabilityConvolution,
    ← integral_sub (convolution_integrable μ f x) (convolution_integrable μ f y)]
  have hh : ∀ z, ‖f (x-z)-f (y-z)‖ ≤ ε/2 := by
    intro z
    rw [← dist_eq_norm]
    apply le_of_lt (hd ?_)
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hxy
  have hi := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hh)
  have hi' : ‖∫ z, f (x-z)-f (y-z) ∂μ‖ ≤ ε/2 := by simpa using hi
  exact hi'.trans_lt (by linarith)

def convolutionBCF (f : E →ᵇ F) (hf : UniformContinuous f) : E →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (probabilityConvolution μ f)
    (convolution_uniformContinuous μ f hf).continuous ‖f‖ (convolution_norm_le μ f)

theorem convolutionBCF_norm_le (f : E →ᵇ F) (hf : UniformContinuous f) :
    ‖convolutionBCF μ f hf‖ ≤ ‖f‖ := by
  apply BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
  rw [BoundedContinuousFunction.norm_def]
  exact dist_nonneg

variable [CompleteSpace E]

theorem convolution_hasFDerivAt (u : BoundedC1 E) (x : E) :
    HasFDerivAt (probabilityConvolution μ u.val.1)
      (probabilityConvolution μ u.val.2 x) x := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x z => u.val.2 (x-z)) (bound := fun _ => ‖u.val.2‖)
    (ε := 1) (by norm_num)
  · exact Eventually.of_forall fun x =>
      (u.val.1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact convolution_integrable μ u.val.1 x
  · exact (u.val.2.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun z x _ => u.val.2.norm_coe_le_norm (x-z)
  · exact integrable_const _
  · apply Eventually.of_forall
    intro z y _
    simpa using (u.property.2.2 (y-z)).comp y ((hasFDerivAt_id y).sub_const z)

def convolutionC1 (u : BoundedC1 E) : BoundedC1 E :=
  ⟨(convolutionBCF μ u.val.1 u.property.1,
    convolutionBCF μ u.val.2 u.property.2.1),
    convolution_uniformContinuous μ u.val.1 u.property.1,
    convolution_uniformContinuous μ u.val.2 u.property.2.1,
    convolution_hasFDerivAt μ u⟩

theorem convolutionC1_norm_le (u : BoundedC1 E) :
    c1Norm E (convolutionC1 μ u) ≤ c1Norm E u :=
  add_le_add (convolutionBCF_norm_le μ u.val.1 u.property.1)
    (convolutionBCF_norm_le μ u.val.2 u.property.2.1)

/-- The paper's Gaussian operator preserves the actual complete C1 space,
including t=0. The gradient is the convolution of the actual derivative. -/
def heatC1 (d : ℕ) (ν t : ℝ≥0) (u : BoundedC1 (Space d)) : BoundedC1 (Space d) :=
  convolutionC1 (gaussianLaw d ν t) u

theorem heatC1_norm_le (d : ℕ) (ν t : ℝ≥0) (u : BoundedC1 (Space d)) :
    c1Norm (Space d) (heatC1 d ν t u) ≤ c1Norm (Space d) u :=
  convolutionC1_norm_le _ u

#print axioms convolution_hasFDerivAt
#print axioms convolutionC1_norm_le
#print axioms heatC1_norm_le
end KM.Analysis
