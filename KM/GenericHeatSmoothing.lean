import KM.HeatSmoothing

/-! The proved first-derivative smoothing estimate with an arbitrary Banach
codomain, in particular the spaces of linear and bilinear maps needed by the
parabolic bootstrap. The kernel and Gaussian law are unchanged. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.Analysis.GenericSmoothing
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators RealInnerProductSpace BoundedContinuousFunction Topology
local instance genericKernelCountability (d : ℕ) (G : Type*) [TopologicalSpace G] :
    SecondCountableTopologyEither (Space d) G := secondCountableTopologyEither_of_left _ _
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The fixed Gaussian law written as a density in the displacement variable. -/
theorem probabilityConvolution_density (d : ℕ) (ν t : ℝ≥0) (hv : 0 < ν^2*t)
    (φ : Space d →ᵇ F) (x : Space d) :
    probabilityConvolution (gaussianLaw d ν t) φ x =
      ∫ y, gaussianDensity d (ν^2*t) (x-y) • φ y ∂coordinateVolume d := by
  rw [probabilityConvolution,gaussianLaw_integral_eq_weighted d ν t hv]
  have h := integral_sub_left_eq_self
    (fun z : Space d => gaussianDensity d (ν^2*t) z • φ (x-z)) (coordinateVolume d) x
  simpa only [sub_sub_cancel] using h.symm

/-- Integrability of the shifted density representation, for every x. -/
theorem densityConvolution_integrable (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (x : Space d) :
    Integrable (fun y => gaussianDensity d v (x-y) • φ y) (coordinateVolume d) := by
  apply ((gaussianDensity_integrable d hv).comp_sub_left x |>.mul_const ‖φ‖).mono'
    (((gaussianDensity_continuous d v).comp (continuous_const.sub continuous_id)).smul
      φ.continuous).aestronglyMeasurable
  apply ae_of_all
  intro y
  dsimp only [Function.comp_apply,id_eq]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (gaussianDensity_nonneg d v (x-y))]
  exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm y) (gaussianDensity_nonneg d v (x-y))

/-- The rank-one integrand for the derivative, with a fixed kernel variable. -/
def smoothedDerivative (d : ℕ) (v : ℝ≥0) (φ : Space d →ᵇ F)
    (x : Space d) : Space d →L[ℝ] F :=
  ∫ z, (gaussianDensityDerivative d v z).smulRight (φ (x-z)) ∂coordinateVolume d

theorem derivativeIntegrand_continuous (d : ℕ) (v : ℝ≥0)
    (φ : Space d →ᵇ F) (x : Space d) :
    Continuous (fun z => (gaussianDensityDerivative d v z).smulRight (φ (x-z))) := by
  exact ((ContinuousLinearMap.smulRightL ℝ (Space d) F).continuous.comp
    (gaussianDensityDerivative_continuous d v)).clm_apply
      (φ.continuous.comp (continuous_const.sub continuous_id))

theorem derivativeIntegrand_integrable (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (x : Space d) :
    Integrable (fun z => (gaussianDensityDerivative d v z).smulRight (φ (x-z)))
      (coordinateVolume d) := by
  apply ((gaussianDensityDerivative_norm_integrable d hv).mul_const ‖φ‖).mono'
    (derivativeIntegrand_continuous d v φ x).aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm (x-z)) (norm_nonneg _)

/-- The shifted integral representation of the same derivative. -/
theorem smoothedDerivative_shift (d : ℕ) (v : ℝ≥0)
    (φ : Space d →ᵇ F) (x : Space d) :
    smoothedDerivative d v φ x =
      ∫ y, (gaussianDensityDerivative d v (x-y)).smulRight (φ y) ∂coordinateVolume d := by
  have h := integral_sub_left_eq_self
    (fun z : Space d => (gaussianDensityDerivative d v z).smulRight (φ (x-z)))
    (coordinateVolume d) x
  simpa only [smoothedDerivative,sub_sub_cancel] using h.symm

/-- Differentiation under the integral with the proved doubled-variance
neighborhood envelope. This requires no derivative of the input function. -/
theorem densityConvolution_hasFDerivAt (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (x₀ : Space d) :
    HasFDerivAt (fun x => ∫ y, gaussianDensity d v (x-y) • φ y ∂coordinateVolume d)
      (smoothedDerivative d v φ x₀) x₀ := by
  rw [smoothedDerivative_shift]
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (ε := 1) (by norm_num)
    (F' := fun x y => (gaussianDensityDerivative d v (x-y)).smulRight (φ y))
    (bound := fun y => gaussianShiftEnvelope d v (x₀-y)*‖φ‖)
  · apply Eventually.of_forall
    intro x
    exact (((gaussianDensity_continuous d v).comp (continuous_const.sub continuous_id)).smul
      φ.continuous).aestronglyMeasurable
  · exact densityConvolution_integrable d hv φ x₀
  · exact (((ContinuousLinearMap.smulRightL ℝ (Space d) F).continuous.comp
      ((gaussianDensityDerivative_continuous d v).comp (continuous_const.sub continuous_id))).clm_apply
        φ.continuous).aestronglyMeasurable
  · apply ae_of_all
    intro y x hx
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hshift : ‖(x₀-y)-(x-y)‖ ≤ 1 := by
      rw [sub_sub_sub_cancel_right,norm_sub_rev]
      exact (show ‖x-x₀‖ < 1 from hx).le
    have hb := gaussianDensityDerivative_shift_bound d hv (x₀-y) (x-y) hshift
    exact mul_le_mul hb (φ.norm_coe_le_norm y) (norm_nonneg _)
      ((norm_nonneg _).trans hb)
  · exact ((gaussianShiftEnvelope_integrable d hv).comp_sub_left x₀).mul_const ‖φ‖
  · apply ae_of_all
    intro y x _
    have h := (gaussianDensity_hasFDerivAt d hv (x-y)).comp x
      ((hasFDerivAt_id x).sub_const y)
    simpa using h.smul_const (φ y)

/-- Positive-time differentiability of the actual previously defined heat
convolution, with its actual derivative. -/
theorem probabilityConvolution_hasFDerivAt (d : ℕ) (ν t : ℝ≥0) (hv : 0 < ν^2*t)
    (φ : Space d →ᵇ F) (x : Space d) :
    HasFDerivAt (probabilityConvolution (gaussianLaw d ν t) φ)
      (smoothedDerivative d (ν^2*t) φ x) x := by
  have heq : probabilityConvolution (gaussianLaw d ν t) φ =
      (fun x => ∫ y, gaussianDensity d (ν^2*t) (x-y) • φ y ∂coordinateVolume d) :=
    funext (probabilityConvolution_density d ν t hv φ)
  rw [heq]
  exact densityConvolution_hasFDerivAt d hv φ x

/-- The derivative has the global supremum bound from the kernel's L1 norm. -/
theorem smoothedDerivative_norm_le (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (x : Space d) :
    ‖smoothedDerivative d v φ x‖ ≤ (Real.sqrt (d : ℝ)/Real.sqrt (v : ℝ))*‖φ‖ := by
  calc
    _ ≤ ∫ z, ‖gaussianDensityDerivative d v z‖*‖φ‖ ∂coordinateVolume d := by
      apply norm_integral_le_of_norm_le
        ((gaussianDensityDerivative_norm_integrable d hv).mul_const ‖φ‖)
      apply ae_of_all
      intro z
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm (x-z)) (norm_nonneg _)
    _ = (∫ z, ‖gaussianDensityDerivative d v z‖ ∂coordinateVolume d)*‖φ‖ := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (gaussianDensityDerivative_L1_le d hv) (norm_nonneg φ)

/-- Uniform continuity uses the input's uniform continuity in the fixed-kernel
representation. No second derivative of the Gaussian is required here. -/
theorem smoothedDerivative_uniformContinuous (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ) :
    UniformContinuous (smoothedDerivative d v φ) := by
  rw [Metric.uniformContinuous_iff] at hφ ⊢
  intro ε hε
  let C := Real.sqrt (d : ℝ)/Real.sqrt (v : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he : 0 < ε/(C+1) := by positivity
  obtain ⟨δ,hδ,hδφ⟩ := hφ (ε/(C+1)) he
  refine ⟨δ,hδ,fun {x y} hxy => ?_⟩
  rw [dist_eq_norm,smoothedDerivative,smoothedDerivative,
    ← integral_sub (derivativeIntegrand_integrable d hv φ x)
      (derivativeIntegrand_integrable d hv φ y)]
  have hpoint : ∀ z : Space d,
      ‖(gaussianDensityDerivative d v z).smulRight (φ (x-z)) -
        (gaussianDensityDerivative d v z).smulRight (φ (y-z))‖ ≤
          ‖gaussianDensityDerivative d v z‖*(ε/(C+1)) := by
    intro z
    have heq : (gaussianDensityDerivative d v z).smulRight (φ (x-z)) -
        (gaussianDensityDerivative d v z).smulRight (φ (y-z)) =
          (gaussianDensityDerivative d v z).smulRight (φ (x-z)-φ (y-z)) := by
      ext w
      simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,smul_sub]
    rw [heq,ContinuousLinearMap.norm_smulRight_apply]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← dist_eq_norm]
    apply le_of_lt (hδφ ?_)
    simpa only [dist_eq_norm,sub_sub_sub_cancel_right] using hxy
  calc
    _ ≤ ∫ z, ‖gaussianDensityDerivative d v z‖*(ε/(C+1)) ∂coordinateVolume d :=
      norm_integral_le_of_norm_le
        ((gaussianDensityDerivative_norm_integrable d hv).mul_const (ε/(C+1)))
        (ae_of_all _ hpoint)
    _ = (∫ z, ‖gaussianDensityDerivative d v z‖ ∂coordinateVolume d)*(ε/(C+1)) :=
      integral_mul_const _ _
    _ ≤ C*(ε/(C+1)) :=
      mul_le_mul_of_nonneg_right (gaussianDensityDerivative_L1_le d hv) he.le
    _ < ε := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < C+1)).mpr
      nlinarith

/-- The globally bounded uniformly continuous derivative as a BCF. -/
def smoothedDerivativeBCF (d : ℕ) (v : ℝ≥0) (hv : 0 < v)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ) :
    Space d →ᵇ (Space d →L[ℝ] F) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (smoothedDerivative d v φ)
    (smoothedDerivative_uniformContinuous d hv φ hφ).continuous
      ((Real.sqrt (d : ℝ)/Real.sqrt (v : ℝ))*‖φ‖) (smoothedDerivative_norm_le d hv φ)


#print axioms probabilityConvolution_hasFDerivAt
#print axioms smoothedDerivative_norm_le
end KM.Analysis.GenericSmoothing
