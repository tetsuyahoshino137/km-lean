import KM.GaussianMoments

/-!
# One-dimensional Gaussian spatial derivative and its L1 bound

Source: `260908main5.tex`, lines 1569–1584, the first-gradient kernel estimate.
This is the actual Mathlib centered Gaussian density and Lebesgue measure.
The derivative and its integrability are proved, not postulated. The absolute
first moment is bounded using the already proved actual second moment.

Only the one-dimensional kernel building block is asserted here, not a
multivariate smoothing theorem or existence of a PDE solution.
-/

noncomputable section
namespace KM.Analysis

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The spatial derivative of the centered Gaussian density of variance v. -/
def gaussianSpatialDerivative (v : ℝ≥0) (x : ℝ) : ℝ :=
  -x / (v : ℝ) * gaussianPDFReal 0 v x

/-- Direct differentiation of the actual exponential density. -/
theorem gaussianPDFReal_hasDerivAt {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (gaussianSpatialDerivative v x) x := by
  have hv' : (v : ℝ) ≠ 0 := ne_of_gt (show (0 : ℝ) < v from hv)
  have hq : HasDerivAt (fun y : ℝ => -(y-0)^2 / (2*(v : ℝ)))
      (-x / (v : ℝ)) x := by
    convert ((((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2*(v : ℝ))) using 1
    simp only [id_eq, sub_zero, pow_one, Nat.cast_ofNat, mul_one]
    field_simp
    <;> ring
  have he := hq.exp.const_mul ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)
  convert he using 1
  dsimp [gaussianSpatialDerivative, gaussianPDFReal]
  ring

/-- The derivative notation denotes the same proved expression. -/
theorem deriv_gaussianPDFReal {v : ℝ≥0} (hv : 0 < v) :
    deriv (gaussianPDFReal 0 v) = gaussianSpatialDerivative v := by
  funext x
  exact (gaussianPDFReal_hasDerivAt hv x).deriv

/-- Exact bridge from Gaussian integrability to Lebesgue integrability after
multiplication by the actual Gaussian density. -/
theorem gaussianReal_integrable_iff_weighted {v : ℝ≥0} (hv : 0 < v) (f : ℝ → ℝ) :
    Integrable f (gaussianReal 0 v) ↔
      Integrable (fun x => gaussianPDFReal 0 v x * f x) volume := by
  rw [gaussianReal_of_var_ne_zero 0 (ne_of_gt hv)]
  simpa only [toReal_gaussianPDF, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (μ := volume)
      (measurable_gaussianPDF 0 v) (ae_of_all _ (fun _ => gaussianPDF_lt_top)) (g := f))

/-- E|X|≤√v from the nonnegative variance of |X| and E[X²]=v. -/
theorem gaussianReal_abs_first_moment_le (v : ℝ≥0) :
    (∫ x : ℝ, |x| ∂gaussianReal 0 v) ≤ Real.sqrt (v : ℝ) := by
  have hmem : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 v) := by
    simpa only [Real.norm_eq_abs, id_eq] using
      (memLp_id_gaussianReal (μ := 0) (v := v) 2).norm
  have hvar := variance_nonneg (fun x : ℝ => |x|) (gaussianReal 0 v)
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, sq_abs] at hvar
  rw [gaussianReal_second_moment] at hvar
  have hs := Real.sq_sqrt (NNReal.coe_nonneg v)
  have hp := Real.sqrt_nonneg (v : ℝ)
  nlinarith

/-- The actual spatial derivative is integrable over all of ℝ. -/
theorem gaussianSpatialDerivative_integrable {v : ℝ≥0} (hv : 0 < v) :
    Integrable (gaussianSpatialDerivative v) volume := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (memLp_id_gaussianReal (μ := 0) (v := v) 2)
  have h := (gaussianReal_integrable_iff_weighted hv (fun x : ℝ => -x / (v : ℝ))).mp
    (hi.neg.div_const (v : ℝ))
  simpa only [gaussianSpatialDerivative, mul_comm] using h

/-- The Lebesgue L1 norm of the derivative is exactly E|X|/v. -/
theorem gaussianSpatialDerivative_integral_abs {v : ℝ≥0} (hv : 0 < v) :
    (∫ x : ℝ, |gaussianSpatialDerivative v x|) =
      (∫ x : ℝ, |x| ∂gaussianReal 0 v) / (v : ℝ) := by
  calc
    _ = ∫ x : ℝ, gaussianPDFReal 0 v x * (|x| / (v : ℝ)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [gaussianSpatialDerivative, abs_mul, abs_div, abs_neg,
        abs_of_nonneg (NNReal.coe_nonneg v), abs_of_nonneg (gaussianPDFReal_nonneg 0 v x)]
      ring
    _ = ∫ x : ℝ, |x| / (v : ℝ) ∂gaussianReal 0 v := by
      simpa only [smul_eq_mul] using
        (integral_gaussianReal_eq_integral_smul (f := fun x : ℝ => |x| / (v : ℝ))
          (ne_of_gt hv)).symm
    _ = _ := integral_div _ _

/-- Sharp scaling sufficient for the source: the constant here is 1 in one
dimension (the exact first-moment constant is not required). -/
theorem gaussianSpatialDerivative_L1_le {v : ℝ≥0} (hv : 0 < v) :
    (∫ x : ℝ, |gaussianSpatialDerivative v x|) ≤ 1 / Real.sqrt (v : ℝ) := by
  rw [gaussianSpatialDerivative_integral_abs hv]
  calc
    _ ≤ Real.sqrt (v : ℝ) / (v : ℝ) :=
      div_le_div_of_nonneg_right (gaussianReal_abs_first_moment_le v) (NNReal.coe_nonneg v)
    _ = _ := by
      have hv' : (v : ℝ) ≠ 0 := ne_of_gt (show (0 : ℝ) < v from hv)
      have hs : Real.sqrt (v : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv)
      field_simp
      exact Real.sq_sqrt (NNReal.coe_nonneg v)

/-- The actual derivative, without referring to the explicit formula, is L1. -/
theorem deriv_gaussianPDFReal_integrable {v : ℝ≥0} (hv : 0 < v) :
    Integrable (deriv (gaussianPDFReal 0 v)) volume := by
  rw [deriv_gaussianPDFReal hv]
  exact gaussianSpatialDerivative_integrable hv

theorem deriv_gaussianPDFReal_L1_le {v : ℝ≥0} (hv : 0 < v) :
    (∫ x : ℝ, |deriv (gaussianPDFReal 0 v) x|) ≤ 1 / Real.sqrt (v : ℝ) := by
  rw [deriv_gaussianPDFReal hv]
  exact gaussianSpatialDerivative_L1_le hv

/-- The heat variance v=ν²t gives exactly the scale 1/(ν√t), for ν,t>0. -/
theorem heat_gaussian_derivative_L1_le (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t) :
    (∫ x : ℝ, |deriv (gaussianPDFReal 0 (ν^2*t)) x|) ≤
      1 / ((ν : ℝ) * Real.sqrt (t : ℝ)) := by
  have hv : 0 < ν^2*t := mul_pos (pow_pos hν 2) ht
  have h := deriv_gaussianPDFReal_L1_le hv
  simpa only [NNReal.coe_mul, NNReal.coe_pow, Real.sqrt_mul (sq_nonneg (ν : ℝ)),
    Real.sqrt_sq (NNReal.coe_nonneg ν)] using h

#print axioms gaussianPDFReal_hasDerivAt
#print axioms gaussianReal_abs_first_moment_le
#print axioms deriv_gaussianPDFReal_integrable
#print axioms deriv_gaussianPDFReal_L1_le
#print axioms heat_gaussian_derivative_L1_le
end KM.Analysis
