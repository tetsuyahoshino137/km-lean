import KM.HeatContinuity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Quantitative Hölder increments of the actual Gaussian heat semigroup.
The second moment is already proved for its actual product/pushforward law;
Jensen supplies the fractional moment without a moment assumption. -/
noncomputable section
namespace KM.Analysis
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal

lemma nonnegative_rpow_le_one_add_sq {r α : ℝ} (hr : 0 ≤ r)
    (hα : 0 ≤ α) (hα2 : α ≤ 2) : r^α ≤ 1+r^2 := by
  by_cases hr1 : r ≤ 1
  · exact (Real.rpow_le_one hr hr1 hα).trans (le_add_of_nonneg_right (sq_nonneg r))
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hr1) hα2
    rw [Real.rpow_two] at h
    exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem gaussianLaw_integrable_norm_rpow (d : ℕ) (ν t : ℝ≥0)
    {α : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 2) :
    Integrable (fun z : Space d => ‖z‖^α) (gaussianLaw d ν t) := by
  have he : Integrable (fun z : Space d => 1+‖z‖^2) (gaussianLaw d ν t) :=
    (integrable_const 1).add (gaussianLaw_integrable_norm_sq d ν t)
  exact he.mono' ((Real.continuous_rpow_const hα).comp continuous_norm).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) α)]
      exact nonnegative_rpow_le_one_add_sq (norm_nonneg z) hα hα2)

/-- Jensen's inequality with exponent α/2 retains the exact dimension,
noise and time scale, including degenerate covariance at time zero. -/
theorem gaussianLaw_fractional_moment_bound (d : ℕ) (ν t : ℝ≥0)
    {α : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 2) :
    (∫ z : Space d, ‖z‖^α ∂gaussianLaw d ν t) ≤
      ((d : ℝ)*(ν : ℝ)^2*(t : ℝ))^(α/2) := by
  have hp : 0 ≤ α/2 := by positivity
  have heq : (fun z : Space d => (‖z‖^2)^(α/2)) = (fun z => ‖z‖^α) := by
    funext z
    rw [← Real.rpow_natCast_mul (norm_nonneg z) 2 (α/2)]
    congr 1
    ring
  have hi : Integrable ((fun r : ℝ => r^(α/2)) ∘ (fun z : Space d => ‖z‖^2))
      (gaussianLaw d ν t) := by
    change Integrable (fun z : Space d => (‖z‖^2)^(α/2)) _
    rw [heq]
    exact gaussianLaw_integrable_norm_rpow d ν t hα hα2
  have hj := (Real.concaveOn_rpow hp (by linarith : α/2 ≤ 1)).le_map_integral
    (Real.continuous_rpow_const hp).continuousOn isClosed_Ici
    (Eventually.of_forall (fun z : Space d => sq_nonneg ‖z‖))
    (gaussianLaw_integrable_norm_sq d ν t) hi
  change (∫ z : Space d, (‖z‖^2)^(α/2) ∂gaussianLaw d ν t) ≤ _ at hj
  rw [heq,gaussianLaw_second_moment] at hj
  exact hj

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Global Hölder continuity in space gives a global quantitative heat
increment in the uniform norm. The Gaussian law remains the actual one. -/
theorem heat_holder_increment (d : ℕ) (ν t : ℝ≥0)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α H : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 2) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) :
    ‖convolutionBCF (gaussianLaw d ν t) φ hφ-φ‖ ≤
      H*((d : ℝ)*(ν : ℝ)^2*(t : ℝ))^(α/2) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  change ‖probabilityConvolution (gaussianLaw d ν t) φ x-φ x‖ ≤ _
  have he : probabilityConvolution (gaussianLaw d ν t) φ x-φ x =
      ∫ z : Space d, φ (x-z)-φ x ∂gaussianLaw d ν t := by
    rw [integral_sub (convolution_integrable _ φ x) (integrable_const _)]
    simp only [probabilityConvolution,integral_const,measureReal_univ_eq_one,one_smul]
  rw [he]
  calc
    _ ≤ ∫ z : Space d, H*‖z‖^α ∂gaussianLaw d ν t :=
      norm_integral_le_of_norm_le ((gaussianLaw_integrable_norm_rpow d ν t hα hα2).const_mul H)
        (Eventually.of_forall fun z => by
          simpa only [sub_sub_cancel_left,norm_neg] using hholder (x-z) x)
    _ = H*(∫ z : Space d, ‖z‖^α ∂gaussianLaw d ν t) := integral_const_mul H _
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussianLaw_fractional_moment_bound d ν t hα hα2) hH

/-- The previous bound with its time power separated explicitly. -/
theorem heat_holder_increment_scaled (d : ℕ) (ν t : ℝ≥0)
    (φ : Space d →ᵇ F) (hφ : UniformContinuous φ)
    {α H : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 2) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) :
    ‖convolutionBCF (gaussianLaw d ν t) φ hφ-φ‖ ≤
      (H*(d : ℝ)^(α/2)*(ν : ℝ)^α)*(t : ℝ)^(α/2) := by
  have h := heat_holder_increment d ν t φ hφ hα hα2 hH hholder
  rw [Real.mul_rpow (by positivity) t.coe_nonneg,
    Real.mul_rpow (Nat.cast_nonneg d) (sq_nonneg _),
    ← Real.rpow_natCast_mul ν.coe_nonneg 2 (α/2)] at h
  norm_num only [Nat.cast_ofNat,mul_div_cancel₀ α (by norm_num : (2 : ℝ) ≠ 0)] at h
  convert h using 1 <;> ring

#print axioms gaussianLaw_fractional_moment_bound
#print axioms heat_holder_increment_scaled
end KM.Analysis
