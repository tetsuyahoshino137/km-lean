import KM.GaussianDerivative

/-!
# The actual multivariate Gaussian density and its derivative

Source: `260908main5.tex`, lines 1569–1584. The reference measure is the
coordinate Lebesgue product transported to Euclidean space by `toLp`.
No identification with the canonical Euclidean volume is assumed.
This is a kernel estimate, not differentiation under a convolution integral
or a solution of the parabolic equation.
-/

set_option maxHeartbeats 800000

noncomputable section
namespace KM.Analysis

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators RealInnerProductSpace

/-- Coordinate Lebesgue product, in the same Euclidean space as the heat law. -/
def coordinateVolume (d : ℕ) : Measure (Space d) :=
  (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).map
    (MeasurableEquiv.toLp 2 (Fin d → ℝ))

/-- Product of the actual one-dimensional centered Gaussian densities. -/
def gaussianDensity (d : ℕ) (v : ℝ≥0) (z : Space d) : ℝ :=
  ∏ i : Fin d, gaussianPDFReal 0 v (z i)

theorem gaussianDensity_nonneg (d : ℕ) (v : ℝ≥0) (z : Space d) :
    0 ≤ gaussianDensity d v z :=
  Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)

theorem gaussianDensity_radial (d : ℕ) (v : ℝ≥0) (z : Space d) :
    gaussianDensity d v z = (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹ ^ d *
      Real.exp (-‖z‖^2 / (2*(v : ℝ))) := by
  simp only [gaussianDensity,gaussianPDFReal,sub_zero,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rw [← Finset.sum_div,Finset.sum_neg_distrib]

theorem gaussianDensity_continuous (d : ℕ) (v : ℝ≥0) : Continuous (gaussianDensity d v) := by
  have heq : gaussianDensity d v = (fun z =>
      (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹ ^ d * Real.exp (-‖z‖^2 / (2*(v : ℝ)))) :=
    funext (gaussianDensity_radial d v)
  rw [heq]
  fun_prop

/-- The actual Fréchet derivative, as a continuous linear functional. -/
def gaussianDensityDerivative (d : ℕ) (v : ℝ≥0) (z : Space d) : Space d →L[ℝ] ℝ :=
  (-1 / (v : ℝ) * gaussianDensity d v z) • innerSL ℝ z

@[simp] theorem gaussianDensityDerivative_apply (d : ℕ) (v : ℝ≥0) (z w : Space d) :
    gaussianDensityDerivative d v z w =
      (-1 / (v : ℝ)) * gaussianDensity d v z * ⟪z,w⟫ := rfl

theorem gaussianDensity_hasFDerivAt (d : ℕ) {v : ℝ≥0} (hv : 0 < v) (z : Space d) :
    HasFDerivAt (gaussianDensity d v) (gaussianDensityDerivative d v z) z := by
  have hv' : (v : ℝ) ≠ 0 := ne_of_gt (show (0 : ℝ) < v from hv)
  have hq : HasFDerivAt (fun w : Space d => -‖w‖^2 / (2*(v : ℝ)))
      ((-1 / (v : ℝ)) • innerSL ℝ z) z := by
    convert ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg.const_mul
      ((2*(v : ℝ))⁻¹)) using 1
    · funext w
      simp only [Pi.neg_apply]
      ring
    · ext w
      simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul]
      field_simp
      <;> ring
  have he := hq.exp.const_mul ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹ ^ d)
  convert he using 1
  · funext w
    exact gaussianDensity_radial d v w
  · ext w
    simp only [gaussianDensityDerivative,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [gaussianDensity_radial]
    ring

theorem fderiv_gaussianDensity (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    fderiv ℝ (gaussianDensity d v) = gaussianDensityDerivative d v := by
  funext z
  exact (gaussianDensity_hasFDerivAt d hv z).fderiv

/-- Exact Euclidean operator norm, including the zero-dimensional case. -/
theorem gaussianDensityDerivative_norm (d : ℕ) (v : ℝ≥0) (z : Space d) :
    ‖gaussianDensityDerivative d v z‖ = gaussianDensity d v z * (‖z‖ / (v : ℝ)) := by
  simp only [gaussianDensityDerivative,norm_smul,Real.norm_eq_abs,abs_mul,abs_div,abs_neg,
    abs_one,abs_of_nonneg (NNReal.coe_nonneg v),
    abs_of_nonneg (gaussianDensity_nonneg d v z),innerSL_apply_norm]
  ring

/-- Transporting a density along a measurable equivalence. -/
theorem map_withDensity_measurableEquiv {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (e : S ≃ᵐ T) (μ : Measure S) (f : T → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity (fun s => f (e s))).map e = (μ.map e).withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs,setLIntegral_map hs hf e.measurable]

/-- The finite product of centered Gaussian laws has the product density. -/
theorem gaussian_pi_withDensity (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 v) =
      (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).withDensity
        (fun z => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (z i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hi : Integrable (fun z : Fin d → ℝ => ∏ i, gaussianPDFReal 0 v (z i))
      (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) :=
    Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 v)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ (fun z => Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 v _)))]
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    integral_nonneg (fun x => gaussianPDFReal_nonneg 0 v x))]
  apply Finset.prod_congr rfl
  intro i _
  exact (gaussianReal_apply_eq_integral 0 (ne_of_gt hv) (s i)).symm

/-- The existing heat law is exactly this density relative to coordinateVolume. -/
theorem gaussianLaw_withDensity (d : ℕ) (ν t : ℝ≥0) (hv : 0 < ν^2*t) :
    gaussianLaw d ν t = (coordinateVolume d).withDensity
      (fun z => ENNReal.ofReal (gaussianDensity d (ν^2*t) z)) := by
  unfold gaussianLaw coordinateVolume
  rw [gaussian_pi_withDensity d hv]
  exact map_withDensity_measurableEquiv (MeasurableEquiv.toLp 2 (Fin d → ℝ))
    (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))
    (fun z : Space d => ENNReal.ofReal (gaussianDensity d (ν^2*t) z))
    ((gaussianDensity_continuous d (ν^2*t)).measurable.ennreal_ofReal)

/-- Gaussian integration is exactly density-weighted coordinate integration. -/
theorem gaussianLaw_integral_eq_weighted (d : ℕ) (ν t : ℝ≥0) (hv : 0 < ν^2*t)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space d → F) :
    (∫ z, f z ∂gaussianLaw d ν t) =
      ∫ z, gaussianDensity d (ν^2*t) z • f z ∂coordinateVolume d := by
  rw [gaussianLaw_withDensity d ν t hv,
    integral_withDensity_eq_integral_toReal_smul
      ((gaussianDensity_continuous d (ν^2*t)).measurable.ennreal_ofReal)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [ENNReal.toReal_ofReal (gaussianDensity_nonneg d (ν^2*t) z)]

/-- The integrability bridge also applies to operator-valued functions. -/
theorem gaussianLaw_integrable_iff_weighted (d : ℕ) (ν t : ℝ≥0) (hv : 0 < ν^2*t)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space d → F) :
    Integrable f (gaussianLaw d ν t) ↔
      Integrable (fun z => gaussianDensity d (ν^2*t) z • f z) (coordinateVolume d) := by
  rw [gaussianLaw_withDensity d ν t hv]
  have heq : (fun z => (ENNReal.ofReal (gaussianDensity d (ν^2*t) z)).toReal • f z) =
      (fun z => gaussianDensity d (ν^2*t) z • f z) := by
    funext z
    rw [ENNReal.toReal_ofReal (gaussianDensity_nonneg d (ν^2*t) z)]
  rw [← heq]
  exact (integrable_withDensity_iff_integrable_smul' (μ := coordinateVolume d)
      ((gaussianDensity_continuous d (ν^2*t)).measurable.ennreal_ofReal)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (g := f))

/-- L2 integrability of the Euclidean radius under the actual law. -/
theorem gaussianLaw_memLp_norm (d : ℕ) (ν t : ℝ≥0) :
    MemLp (fun z : Space d => ‖z‖) 2 (gaussianLaw d ν t) := by
  exact (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    (gaussianLaw_integrable_norm_sq d ν t)

theorem gaussianLaw_integrable_norm (d : ℕ) (ν t : ℝ≥0) :
    Integrable (fun z : Space d => ‖z‖) (gaussianLaw d ν t) :=
  MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (gaussianLaw_memLp_norm d ν t)

/-- E||Z||≤√(dν²t), from the actual second moment and nonnegative variance. -/
theorem gaussianLaw_norm_first_moment_le (d : ℕ) (ν t : ℝ≥0) :
    (∫ z : Space d, ‖z‖ ∂gaussianLaw d ν t) ≤
      Real.sqrt ((d : ℝ)*(ν : ℝ)^2*(t : ℝ)) := by
  have hvar := variance_nonneg (fun z : Space d => ‖z‖) (gaussianLaw d ν t)
  rw [variance_eq_sub (gaussianLaw_memLp_norm d ν t)] at hvar
  simp only [Pi.pow_apply] at hvar
  rw [gaussianLaw_second_moment] at hvar
  have hs := Real.sq_sqrt (show 0 ≤ (d : ℝ)*(ν : ℝ)^2*(t : ℝ) by positivity)
  have hp := Real.sqrt_nonneg ((d : ℝ)*(ν : ℝ)^2*(t : ℝ))
  nlinarith

theorem gaussianDensityDerivative_continuous (d : ℕ) (v : ℝ≥0) :
    Continuous (gaussianDensityDerivative d v) :=
  (continuous_const.mul (gaussianDensity_continuous d v)).smul (innerSL ℝ).continuous

/-- Integrability of the exact operator norm of the kernel derivative. -/
theorem gaussianDensityDerivative_norm_integrable (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    Integrable (fun z => ‖gaussianDensityDerivative d v z‖) (coordinateVolume d) := by
  have h := (gaussianLaw_integrable_iff_weighted d 1 v (by simpa using hv)
    (fun z : Space d => ‖z‖ / (v : ℝ))).mp
      ((gaussianLaw_integrable_norm d 1 v).div_const (v : ℝ))
  simpa only [one_pow,one_mul,smul_eq_mul,gaussianDensityDerivative_norm] using h

/-- The actual continuous linear derivative is Bochner integrable. -/
theorem gaussianDensityDerivative_integrable (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    Integrable (gaussianDensityDerivative d v) (coordinateVolume d) :=
  (gaussianDensityDerivative_norm_integrable d hv).mono'
    (gaussianDensityDerivative_continuous d v).aestronglyMeasurable
    (ae_of_all _ (fun _ => le_rfl))

/-- Exact identity underlying the Euclidean operator-norm bound. -/
theorem gaussianDensityDerivative_integral_norm (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    (∫ z, ‖gaussianDensityDerivative d v z‖ ∂coordinateVolume d) =
      (∫ z : Space d, ‖z‖ ∂gaussianLaw d 1 v) / (v : ℝ) := by
  simp_rw [gaussianDensityDerivative_norm]
  have he := gaussianLaw_integral_eq_weighted d 1 v (by simpa using hv)
    (fun z : Space d => ‖z‖ / (v : ℝ))
  simp only [one_pow,one_mul,smul_eq_mul] at he
  rw [← he]
  exact integral_div _ _

/-- The source's dimensional constant can be taken as √d for this kernel. -/
theorem gaussianDensityDerivative_L1_le (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    (∫ z, ‖gaussianDensityDerivative d v z‖ ∂coordinateVolume d) ≤
      Real.sqrt (d : ℝ) / Real.sqrt (v : ℝ) := by
  rw [gaussianDensityDerivative_integral_norm d hv]
  have hmean : (∫ z : Space d, ‖z‖ ∂gaussianLaw d 1 v) ≤ Real.sqrt ((d : ℝ)*(v : ℝ)) := by
    simpa only [NNReal.coe_one,one_pow,mul_one] using gaussianLaw_norm_first_moment_le d 1 v
  have heq : Real.sqrt (v : ℝ) / (v : ℝ) = 1 / Real.sqrt (v : ℝ) := by
    have hv' : (v : ℝ) ≠ 0 := ne_of_gt (show (0 : ℝ) < v from hv)
    have hs : Real.sqrt (v : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv)
    field_simp
    exact Real.sq_sqrt (NNReal.coe_nonneg v)
  calc
    _ ≤ Real.sqrt ((d : ℝ)*(v : ℝ)) / (v : ℝ) :=
      div_le_div_of_nonneg_right hmean (NNReal.coe_nonneg v)
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d),mul_div_assoc,heq,mul_one_div]

/-- Integrability stated using Lean's actual fderiv operator. -/
theorem fderiv_gaussianDensity_integrable (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    Integrable (fderiv ℝ (gaussianDensity d v)) (coordinateVolume d) := by
  rw [fderiv_gaussianDensity d hv]
  exact gaussianDensityDerivative_integrable d hv

theorem fderiv_gaussianDensity_L1_le (d : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    (∫ z, ‖fderiv ℝ (gaussianDensity d v) z‖ ∂coordinateVolume d) ≤
      Real.sqrt (d : ℝ) / Real.sqrt (v : ℝ) := by
  rw [fderiv_gaussianDensity d hv]
  exact gaussianDensityDerivative_L1_le d hv

/-- Exact source scale √d/(ν√t) for covariance ν²t I_d, ν,t>0. -/
theorem heat_gaussianDensity_fderiv_L1_le (d : ℕ) (ν t : ℝ≥0)
    (hν : 0 < ν) (ht : 0 < t) :
    (∫ z, ‖fderiv ℝ (gaussianDensity d (ν^2*t)) z‖ ∂coordinateVolume d) ≤
      Real.sqrt (d : ℝ) / ((ν : ℝ)*Real.sqrt (t : ℝ)) := by
  have h := fderiv_gaussianDensity_L1_le d (mul_pos (pow_pos hν 2) ht)
  simpa only [NNReal.coe_mul,NNReal.coe_pow,Real.sqrt_mul (sq_nonneg (ν : ℝ)),
    Real.sqrt_sq (NNReal.coe_nonneg ν)] using h

#print axioms gaussianDensity_hasFDerivAt
#print axioms gaussianLaw_withDensity
#print axioms fderiv_gaussianDensity_integrable
#print axioms fderiv_gaussianDensity_L1_le
#print axioms heat_gaussianDensity_fderiv_L1_le
end KM.Analysis
