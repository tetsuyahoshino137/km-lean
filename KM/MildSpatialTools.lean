import KM.MildGradientBounds

/-! Spatial evaluation and Hölder estimates commute with the actual
C1-valued Bochner integral. Kernel estimates are supplied in the following
module and discharged there for the actual Duhamel operator. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal

def c1DerivativeDifferenceCLM (d : ℕ) (x y : Space d) :
    BoundedC1 (Space d) →L[ℝ] (Space d →L[ℝ] Space d) where
  toFun u := u.val.2 x-u.val.2 y
  map_add' u w := by
    change (u.val.2 x+w.val.2 x)-(u.val.2 y+w.val.2 y) =
      (u.val.2 x-u.val.2 y)+(w.val.2 x-w.val.2 y)
    abel
  map_smul' c u := by
    change c • u.val.2 x-c • u.val.2 y = c • (u.val.2 x-u.val.2 y)
    rw [smul_sub]
  cont := by
    let Lx : (Space d →ᵇ (Space d →L[ℝ] Space d)) →L[ℝ] (Space d →L[ℝ] Space d) :=
      BoundedContinuousFunction.evalCLM ℝ x
    let Ly : (Space d →ᵇ (Space d →L[ℝ] Space d)) →L[ℝ] (Space d →L[ℝ] Space d) :=
      BoundedContinuousFunction.evalCLM ℝ y
    exact (Lx.continuous.comp (c1DerivativeCLM d).continuous).sub
      (Ly.continuous.comp (c1DerivativeCLM d).continuous)

@[simp] theorem c1DerivativeDifferenceCLM_apply (d : ℕ) (x y : Space d)
    (u : BoundedC1 (Space d)) :
    c1DerivativeDifferenceCLM d x y u = u.val.2 x-u.val.2 y := rfl

/-- Integral version of the global spatial Hölder bound. -/
theorem c1Integral_derivative_holder (d : ℕ)
    (G : ℝ → BoundedC1 (Space d)) {t α : ℝ} (ht : 0 ≤ t)
    (hG : IntervalIntegrable G volume 0 t) (C : ℝ → ℝ)
    (hC : IntervalIntegrable C volume 0 t)
    (hholder : ∀ r ∈ Set.Ioc 0 t, ∀ x y : Space d,
      ‖(G r).val.2 x-(G r).val.2 y‖ ≤ C r*‖x-y‖^α) (x y : Space d) :
    ‖(∫ r in (0 : ℝ)..t,G r).val.2 x-(∫ r in (0 : ℝ)..t,G r).val.2 y‖ ≤
      (∫ r in (0 : ℝ)..t,C r)*‖x-y‖^α := by
  change ‖c1DerivativeDifferenceCLM d x y (∫ r in (0 : ℝ)..t,G r)‖ ≤ _
  rw [← realCLM_intervalIntegral (c1DerivativeDifferenceCLM d x y) hG,
    ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _ (hC.mul_const (‖x-y‖^α))
  apply Eventually.of_forall
  intro r hr
  exact hholder r hr x y

/-- The actual derivative component after integrating C1 kernels is its
actual Fréchet derivative, since the integral stays in the closed C1 space. -/
theorem c1Integral_hasFDerivAt (d : ℕ) (G : ℝ → BoundedC1 (Space d)) (t : ℝ)
    (x : Space d) :
    HasFDerivAt (∫ r in (0 : ℝ)..t,G r).val.1 ((∫ r in (0 : ℝ)..t,G r).val.2 x) x :=
  (∫ r in (0 : ℝ)..t,G r).property.2.2 x


/-- Probability convolution preserves a global spatial Hölder constant. -/
theorem probabilityConvolution_holder (d : ℕ) (μ : Measure (Space d))
    [IsProbabilityMeasure μ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : Space d →ᵇ F) {H α : ℝ}
    (hholder : ∀ x y : Space d, ‖φ x-φ y‖ ≤ H*‖x-y‖^α) (x y : Space d) :
    ‖probabilityConvolution μ φ x-probabilityConvolution μ φ y‖ ≤ H*‖x-y‖^α := by
  rw [probabilityConvolution,probabilityConvolution,
    ← integral_sub (convolution_integrable μ φ x) (convolution_integrable μ φ y)]
  have hh := norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall fun z : Space d => by
      simpa only [sub_sub_sub_cancel_right] using hholder (x-z) (y-z))
  simpa only [measureReal_univ_eq_one,one_mul,mul_one] using hh

/-- The initial heat term keeps the Hölder bound of its actual derivative,
including time zero. -/
theorem heatC1_derivative_holder (d : ℕ) (ν t : ℝ≥0) (u0 : BoundedC1 (Space d))
    {H α : ℝ} (hholder : ∀ x y : Space d, ‖u0.val.2 x-u0.val.2 y‖ ≤ H*‖x-y‖^α)
    (x y : Space d) :
    ‖(heatC1 d ν t u0).val.2 x-(heatC1 d ν t u0).val.2 y‖ ≤ H*‖x-y‖^α :=
  probabilityConvolution_holder d (gaussianLaw d ν t) u0.val.2 hholder x y

#print axioms c1Integral_derivative_holder
#print axioms heatC1_derivative_holder
end KM.Analysis
