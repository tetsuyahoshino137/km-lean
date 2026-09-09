import Mathlib

/-! The probability-convolution part of the Gaussian heat operator,
TeX 1570–1583. The gradient kernel estimate, semigroup differentiability,
Volterra bound, global PDE solution and Hölder bootstrap are not proved here.
This module must not be reported as `lem:parabolic`. -/
noncomputable section
namespace KM.Analysis
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Independent centered coordinates of variance ν²t, represented in the
Euclidean normed space rather than the sup-norm function space. -/
def gaussianLaw (d : ℕ) (ν t : ℝ≥0) : Measure (Space d) :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 (ν^2*t))).map
    (MeasurableEquiv.toLp 2 (Fin d → ℝ))

instance gaussianLaw_probability (d : ℕ) (ν t : ℝ≥0) :
    IsProbabilityMeasure (gaussianLaw d ν t) := by
  unfold gaussianLaw
  exact Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable

def heat (d : ℕ) (ν t : ℝ≥0) (φ : Space d → Space d) (x : Space d) : Space d :=
  ∫ z, φ (x-z) ∂gaussianLaw d ν t

theorem heat_integrable {d : ℕ} (ν t : ℝ≥0) {φ : Space d → Space d}
    (hφ : Continuous φ) {M : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ M) (x : Space d) :
    Integrable (fun z => φ (x-z)) (gaussianLaw d ν t) := by
  apply (integrable_const M).mono'
    (hφ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact Eventually.of_forall (fun z => hbound (x-z))

/-- The first estimate of eq:heat_first_estimates, globally in x. -/
theorem heat_norm_le {d : ℕ} (ν t : ℝ≥0) {φ : Space d → Space d}
    {M : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ M) (x : Space d) :
    ‖heat d ν t φ x‖ ≤ M := by
  simpa [heat] using norm_integral_le_of_norm_le_const
    (μ := gaussianLaw d ν t) (Eventually.of_forall (fun z => hbound (x-z)))

theorem heat_sub {d : ℕ} (ν t : ℝ≥0) {φ ψ : Space d → Space d}
    (hφ : Continuous φ) (hψ : Continuous ψ) {M P : ℝ}
    (hboundφ : ∀ x, ‖φ x‖ ≤ M) (hboundψ : ∀ x, ‖ψ x‖ ≤ P) (x : Space d) :
    heat d ν t (fun x => φ x-ψ x) x = heat d ν t φ x-heat d ν t ψ x := by
  exact integral_sub (heat_integrable ν t hφ hboundφ x)
    (heat_integrable ν t hψ hboundψ x)

theorem heat_uniform_contraction {d : ℕ} (ν t : ℝ≥0) {φ ψ : Space d → Space d}
    (hφ : Continuous φ) (hψ : Continuous ψ) {M P C : ℝ}
    (hboundφ : ∀ x, ‖φ x‖ ≤ M) (hboundψ : ∀ x, ‖ψ x‖ ≤ P)
    (hdiff : ∀ x, ‖φ x-ψ x‖ ≤ C) (x : Space d) :
    ‖heat d ν t φ x-heat d ν t ψ x‖ ≤ C := by
  rw [← heat_sub ν t hφ hψ hboundφ hboundψ]
  exact heat_norm_le ν t hdiff x

theorem heat_preserves_lipschitz {d : ℕ} (ν t : ℝ≥0) {φ : Space d → Space d}
    (hφ : Continuous φ) {M L : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ M)
    (hLip : ∀ x y, ‖φ x-φ y‖ ≤ L*‖x-y‖) (x y : Space d) :
    ‖heat d ν t φ x-heat d ν t φ y‖ ≤ L*‖x-y‖ := by
  have hi := heat_integrable ν t hφ hbound x
  have hj := heat_integrable ν t hφ hbound y
  change ‖(∫ z, φ (x-z) ∂gaussianLaw d ν t) -
    (∫ z, φ (y-z) ∂gaussianLaw d ν t)‖ ≤ L*‖x-y‖
  rw [← integral_sub hi hj]
  apply (norm_integral_le_of_norm_le_const ?_).trans_eq
    (by simp : (L*‖x-y‖)*(gaussianLaw d ν t).real Set.univ = L*‖x-y‖)
  apply Eventually.of_forall
  intro z
  simpa only [sub_sub_sub_cancel_right] using hLip (x-z) (y-z)

#print axioms heat_integrable
#print axioms heat_uniform_contraction
#print axioms heat_preserves_lipschitz
end KM.Analysis
