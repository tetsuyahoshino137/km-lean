import KM.GaussianDensity

/-!
# Positive-time smoothing for the actual Gaussian heat operator

Source: `260908main5.tex`, lines 1577–1584.  The coordinate reference measure
is proved translation invariant. Differentiation under the integral uses a
proved integrable bound on a whole neighborhood, obtained from the Gaussian
of twice the variance. No domination or smoothing assertion is an input.
-/

set_option maxHeartbeats 1000000
noncomputable section
namespace KM.Analysis

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators RealInnerProductSpace BoundedContinuousFunction Topology

instance coordinateVolume_addHaar (d : ℕ) : IsAddHaarMeasure (coordinateVolume d) := by
  change IsAddHaarMeasure ((volume : Measure (Fin d → ℝ)).map
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm)
  infer_instance

instance coordinateVolume_negInvariant (d : ℕ) : IsNegInvariant (coordinateVolume d) := by
  infer_instance

/-- The fixed Gaussian law written as a density in the displacement variable. -/
theorem probabilityConvolution_density (d : ℕ) (ν t : ℝ≥0) (hv : 0 < ν^2*t)
    (φ : Space d →ᵇ Space d) (x : Space d) :
    probabilityConvolution (gaussianLaw d ν t) φ x =
      ∫ y, gaussianDensity d (ν^2*t) (x-y) • φ y ∂coordinateVolume d := by
  rw [probabilityConvolution,gaussianLaw_integral_eq_weighted d ν t hv]
  have h := integral_sub_left_eq_self
    (fun z : Space d => gaussianDensity d (ν^2*t) z • φ (x-z)) (coordinateVolume d) x
  simpa only [sub_sub_cancel] using h.symm

def gaussianRadialConstant (d : ℕ) (v : ℝ≥0) : ℝ :=
  (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹ ^ d

theorem gaussianRadialConstant_pos (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    0 < gaussianRadialConstant d v := by
  unfold gaussianRadialConstant
  have hv' : (0 : ℝ) < v := hv
  positivity

/-- A finite constant depending only on d and positive variance v. -/
def gaussianShiftConstant (d : ℕ) (v : ℝ≥0) : ℝ :=
  gaussianRadialConstant d v * Real.exp (1/(2*(v : ℝ))) /
    (gaussianRadialConstant d (2*v) * (v : ℝ))

def gaussianShiftEnvelope (d : ℕ) (v : ℝ≥0) (u : Space d) : ℝ :=
  gaussianShiftConstant d v * gaussianDensity d (2*v) u * (‖u‖+1)

theorem gaussianShiftEnvelope_integrable (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    Integrable (gaussianShiftEnvelope d v) (coordinateVolume d) := by
  have h2 : 0 < (2 : ℝ≥0)*v := mul_pos (by norm_num) hv
  have hi := (gaussianLaw_integrable_norm d 1 (2*v)).add (integrable_const (1 : ℝ))
  have h := (gaussianLaw_integrable_iff_weighted d 1 (2*v) (by simpa using h2)
    (fun z : Space d => ‖z‖+1)).mp hi
  simp only [one_pow,one_mul,smul_eq_mul] at h
  change Integrable (fun u => gaussianShiftConstant d v * gaussianDensity d (2*v) u * (‖u‖+1)) _
  simpa only [mul_assoc] using h.const_mul (gaussianShiftConstant d v)

/-- A whole-neighborhood bound for the actual kernel derivative. -/
theorem gaussianDensityDerivative_shift_bound (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (u w : Space d) (huw : ‖u-w‖ ≤ 1) :
    ‖gaussianDensityDerivative d v w‖ ≤ gaussianShiftEnvelope d v u := by
  have hv' : (0 : ℝ) < v := hv
  have hav := gaussianRadialConstant_pos d hv
  have ha2 := gaussianRadialConstant_pos d (mul_pos (by norm_num : (0 : ℝ≥0) < 2) hv)
  have hnormu : ‖u‖ ≤ ‖w‖+1 := by
    have h := norm_add_le (u-w) w
    rw [sub_add_cancel] at h
    linarith
  have hnormw : ‖w‖ ≤ ‖u‖+1 := by
    have h := norm_add_le (w-u) u
    rw [sub_add_cancel,norm_sub_rev] at h
    linarith
  have hsq : ‖u‖^2 ≤ 2*‖w‖^2+2 := by
    nlinarith [norm_nonneg u,norm_nonneg w,sq_nonneg (‖w‖-1)]
  have hexp : Real.exp (-‖w‖^2/(2*(v : ℝ))) ≤
      Real.exp (1/(2*(v : ℝ))) * Real.exp (-‖u‖^2/(4*(v : ℝ))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq : -‖w‖^2/(2*(v : ℝ)) ≤ (2-‖u‖^2)/(4*(v : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    convert hq using 1
    field_simp
    <;> ring
  calc
    _ = gaussianRadialConstant d v * Real.exp (-‖w‖^2/(2*(v : ℝ))) *
        (‖w‖/(v : ℝ)) := by
      rw [gaussianDensityDerivative_norm,gaussianDensity_radial]
      rfl
    _ ≤ gaussianRadialConstant d v *
        (Real.exp (1/(2*(v : ℝ))) * Real.exp (-‖u‖^2/(4*(v : ℝ)))) *
        ((‖u‖+1)/(v : ℝ)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hexp hav.le
      · exact div_le_div_of_nonneg_right hnormw hv'.le
      · positivity
      · positivity
    _ = gaussianShiftEnvelope d v u := by
      unfold gaussianShiftEnvelope gaussianShiftConstant
      rw [gaussianDensity_radial]
      change _ = gaussianRadialConstant d v * Real.exp (1/(2*(v : ℝ))) /
        (gaussianRadialConstant d (2*v) * (v : ℝ)) *
        (gaussianRadialConstant d (2*v) * Real.exp (-‖u‖^2/(2*((2*v : ℝ≥0) : ℝ)))) * (‖u‖+1)
      simp only [NNReal.coe_mul,NNReal.coe_ofNat]
      have hden : 2*(2*(v : ℝ)) = 4*(v : ℝ) := by ring
      rw [hden]
      field_simp
      <;> ring

/-- The density itself is integrable under coordinateVolume. -/
theorem gaussianDensity_integrable (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    Integrable (gaussianDensity d v) (coordinateVolume d) := by
  have h := (gaussianLaw_integrable_iff_weighted d 1 v (by simpa using hv)
    (fun _ : Space d => (1 : ℝ))).mp (integrable_const 1)
  simpa only [one_pow,one_mul,smul_eq_mul,mul_one] using h

/-- Integrability of the shifted density representation, for every x. -/
theorem densityConvolution_integrable (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ Space d) (x : Space d) :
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
def smoothedDerivative (d : ℕ) (v : ℝ≥0) (φ : Space d →ᵇ Space d)
    (x : Space d) : Space d →L[ℝ] Space d :=
  ∫ z, (gaussianDensityDerivative d v z).smulRight (φ (x-z)) ∂coordinateVolume d

theorem derivativeIntegrand_continuous (d : ℕ) (v : ℝ≥0)
    (φ : Space d →ᵇ Space d) (x : Space d) :
    Continuous (fun z => (gaussianDensityDerivative d v z).smulRight (φ (x-z))) := by
  exact ((ContinuousLinearMap.smulRightL ℝ (Space d) (Space d)).continuous.comp
    (gaussianDensityDerivative_continuous d v)).clm_apply
      (φ.continuous.comp (continuous_const.sub continuous_id))

theorem derivativeIntegrand_integrable (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ Space d) (x : Space d) :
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
    (φ : Space d →ᵇ Space d) (x : Space d) :
    smoothedDerivative d v φ x =
      ∫ y, (gaussianDensityDerivative d v (x-y)).smulRight (φ y) ∂coordinateVolume d := by
  have h := integral_sub_left_eq_self
    (fun z : Space d => (gaussianDensityDerivative d v z).smulRight (φ (x-z)))
    (coordinateVolume d) x
  simpa only [smoothedDerivative,sub_sub_cancel] using h.symm

/-- Differentiation under the integral with the proved doubled-variance
neighborhood envelope. This requires no derivative of the input function. -/
theorem densityConvolution_hasFDerivAt (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ Space d) (x₀ : Space d) :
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
  · exact (((ContinuousLinearMap.smulRightL ℝ (Space d) (Space d)).continuous.comp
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
    (φ : Space d →ᵇ Space d) (x : Space d) :
    HasFDerivAt (probabilityConvolution (gaussianLaw d ν t) φ)
      (smoothedDerivative d (ν^2*t) φ x) x := by
  have heq : probabilityConvolution (gaussianLaw d ν t) φ =
      (fun x => ∫ y, gaussianDensity d (ν^2*t) (x-y) • φ y ∂coordinateVolume d) :=
    funext (probabilityConvolution_density d ν t hv φ)
  rw [heq]
  exact densityConvolution_hasFDerivAt d hv φ x

/-- The derivative has the global supremum bound from the kernel's L1 norm. -/
theorem smoothedDerivative_norm_le (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    (φ : Space d →ᵇ Space d) (x : Space d) :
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
    (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) :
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
    (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) :
    Space d →ᵇ (Space d →L[ℝ] Space d) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (smoothedDerivative d v φ)
    (smoothedDerivative_uniformContinuous d hv φ hφ).continuous
      ((Real.sqrt (d : ℝ)/Real.sqrt (v : ℝ))*‖φ‖) (smoothedDerivative_norm_le d hv φ)

/-- The actual positive-time heat output lies in the paper's complete C1 space. -/
def positiveTimeHeatC1 (d : ℕ) (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t)
    (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) : BoundedC1 (Space d) :=
  ⟨(convolutionBCF (gaussianLaw d ν t) φ hφ,
    smoothedDerivativeBCF d (ν^2*t) (mul_pos (pow_pos hν 2) ht) φ hφ),
    convolution_uniformContinuous _ φ hφ,
    smoothedDerivative_uniformContinuous d (mul_pos (pow_pos hν 2) ht) φ hφ,
    probabilityConvolution_hasFDerivAt d ν t (mul_pos (pow_pos hν 2) ht) φ⟩

@[simp] theorem positiveTimeHeatC1_value (d : ℕ) (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t)
    (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) :
    (positiveTimeHeatC1 d ν t hν ht φ hφ).val.1 = convolutionBCF (gaussianLaw d ν t) φ hφ := rfl

/-- The source estimate with C_d=√d, as a supremum norm over the entire space. -/
theorem positiveTimeHeatC1_derivative_norm_le (d : ℕ) (ν t : ℝ≥0)
    (hν : 0 < ν) (ht : 0 < t) (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) :
    ‖(positiveTimeHeatC1 d ν t hν ht φ hφ).val.2‖ ≤
      (Real.sqrt (d : ℝ)/((ν : ℝ)*Real.sqrt (t : ℝ)))*‖φ‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  have h := smoothedDerivative_norm_le d (mul_pos (pow_pos hν 2) ht) φ x
  simpa only [NNReal.coe_mul,NNReal.coe_pow,Real.sqrt_mul (sq_nonneg (ν : ℝ)),
    Real.sqrt_sq (NNReal.coe_nonneg ν)] using h

/-- Both parts of the source's sum norm, with the correct singular scale. -/
theorem positiveTimeHeatC1_norm_le (d : ℕ) (ν t : ℝ≥0)
    (hν : 0 < ν) (ht : 0 < t) (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) :
    c1Norm (Space d) (positiveTimeHeatC1 d ν t hν ht φ hφ) ≤
      (1+Real.sqrt (d : ℝ)/((ν : ℝ)*Real.sqrt (t : ℝ)))*‖φ‖ := by
  have h₁ := convolutionBCF_norm_le (gaussianLaw d ν t) φ hφ
  have h₂ := positiveTimeHeatC1_derivative_norm_le d ν t hν ht φ hφ
  change ‖convolutionBCF (gaussianLaw d ν t) φ hφ‖ +
    ‖(positiveTimeHeatC1 d ν t hν ht φ hφ).val.2‖ ≤ _
  nlinarith

/-- The same derivative theorem applied directly to the existing heat BCF. -/
theorem heatBCF_hasFDerivAt (d : ℕ) (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t)
    (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) (x : Space d) :
    HasFDerivAt (convolutionBCF (gaussianLaw d ν t) φ hφ)
      (smoothedDerivative d (ν^2*t) φ x) x :=
  probabilityConvolution_hasFDerivAt d ν t (mul_pos (pow_pos hν 2) ht) φ x

/-- Uniform gradient estimate in actual fderiv notation. -/
theorem heatBCF_fderiv_norm_le (d : ℕ) (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t)
    (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) (x : Space d) :
    ‖fderiv ℝ (convolutionBCF (gaussianLaw d ν t) φ hφ) x‖ ≤
      (Real.sqrt (d : ℝ)/((ν : ℝ)*Real.sqrt (t : ℝ)))*‖φ‖ := by
  rw [(heatBCF_hasFDerivAt d ν t hν ht φ hφ x).fderiv]
  have h := smoothedDerivative_norm_le d (mul_pos (pow_pos hν 2) ht) φ x
  simpa only [NNReal.coe_mul,NNReal.coe_pow,Real.sqrt_mul (sq_nonneg (ν : ℝ)),
    Real.sqrt_sq (NNReal.coe_nonneg ν)] using h

theorem heatBCF_fderiv_uniformContinuous (d : ℕ) (ν t : ℝ≥0)
    (hν : 0 < ν) (ht : 0 < t) (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) :
    UniformContinuous (fderiv ℝ (convolutionBCF (gaussianLaw d ν t) φ hφ)) := by
  have heq : fderiv ℝ (convolutionBCF (gaussianLaw d ν t) φ hφ) =
      smoothedDerivative d (ν^2*t) φ := by
    funext x
    exact (heatBCF_hasFDerivAt d ν t hν ht φ hφ x).fderiv
  rw [heq]
  exact smoothedDerivative_uniformContinuous d (mul_pos (pow_pos hν 2) ht) φ hφ

#print axioms coordinateVolume_addHaar
#print axioms probabilityConvolution_density
#print axioms gaussianDensityDerivative_shift_bound
#print axioms gaussianShiftEnvelope_integrable
#print axioms probabilityConvolution_hasFDerivAt
#print axioms smoothedDerivative_uniformContinuous
#print axioms positiveTimeHeatC1
#print axioms positiveTimeHeatC1_derivative_norm_le
#print axioms positiveTimeHeatC1_norm_le
#print axioms heatBCF_fderiv_norm_le
#print axioms heatBCF_fderiv_uniformContinuous
end KM.Analysis
