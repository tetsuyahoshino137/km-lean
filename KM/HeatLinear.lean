import KM.MildFixedPoint

/-! Linearity and integral transport for the actual C1 heat operator. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

theorem heatC1_add (d : ℕ) (ν t : ℝ≥0) (u w : BoundedC1 (Space d)) :
    heatC1 d ν t (u+w) = heatC1 d ν t u+heatC1 d ν t w := by
  apply boundedC1_ext_value
  apply BoundedContinuousFunction.ext
  intro x
  change (∫ z, u.val.1 (x-z)+w.val.1 (x-z) ∂gaussianLaw d ν t) =
    (∫ z, u.val.1 (x-z) ∂gaussianLaw d ν t)+(∫ z, w.val.1 (x-z) ∂gaussianLaw d ν t)
  exact integral_add (convolution_integrable _ _ x) (convolution_integrable _ _ x)

theorem heatC1_smul (d : ℕ) (ν t : ℝ≥0) (c : ℝ) (u : BoundedC1 (Space d)) :
    heatC1 d ν t (c • u) = c • heatC1 d ν t u := by
  apply boundedC1_ext_value
  apply BoundedContinuousFunction.ext
  intro x
  change (∫ z, c • u.val.1 (x-z) ∂gaussianLaw d ν t) =
    c • (∫ z, u.val.1 (x-z) ∂gaussianLaw d ν t)
  exact integral_smul c _

/-- The actual heat operator as a bounded linear operator on actual C1 functions. -/
def heatC1CLM (d : ℕ) (ν t : ℝ≥0) : BoundedC1 (Space d) →L[ℝ] BoundedC1 (Space d) where
  toFun := heatC1 d ν t
  map_add' := heatC1_add d ν t
  map_smul' := heatC1_smul d ν t
  cont := heatC1_continuous_family d ν (fun _ : BoundedC1 (Space d) => t) continuous_const
    id continuous_id

@[simp] theorem heatC1_zero_function (d : ℕ) (ν t : ℝ≥0) : heatC1 d ν t 0 = 0 :=
  (heatC1CLM d ν t).map_zero

/-- Heat can be passed through any integrable C1-valued time integral. -/
theorem heatC1_intervalIntegral (d : ℕ) (ν r : ℝ≥0) {a b : ℝ}
    (F : ℝ → BoundedC1 (Space d)) (hF : IntervalIntegrable F volume a b) :
    heatC1 d ν r (∫ s in a..b,F s) = ∫ s in a..b,heatC1 d ν r (F s) :=
  ((heatC1CLM d ν r).intervalIntegral_comp_comm hF).symm

#print axioms heatC1CLM
#print axioms heatC1_intervalIntegral
end KM.Analysis
