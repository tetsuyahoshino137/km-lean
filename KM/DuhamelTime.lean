import KM.HeatBCFTime
import KM.MovingIntegral
import KM.MildOperator

/-! Time-zero differentiation of the actual heat Duhamel integral. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace KM.Analysis
open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def valueDuhamel (d : ℕ) (ν : ℝ≥0) (q : ℝ → Space d →ᵇ F)
    (huc : ∀ s,UniformContinuous (q s)) (t : ℝ) : Space d →ᵇ F :=
  ∫ s in (0 : ℝ)..t, convolutionBCF (gaussianLaw d ν (Real.toNNReal (t-s))) (q s) (huc s)

theorem valueDuhamel_hasDerivAt_zero (d : ℕ) (ν : ℝ≥0) (q : ℝ → Space d →ᵇ F)
    (hq : Continuous q) (huc : ∀ s,UniformContinuous (q s)) :
    HasDerivAt (valueDuhamel d ν q huc) (q 0) 0 := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      convolutionBCF (gaussianLaw d ν (Real.toNNReal (p.1-p.2))) (q p.2) (huc p.2)) :=
    heatBCF_continuous_family d ν _ (by fun_prop) _ (hq.comp continuous_snd) _
  simpa only [sub_self,Real.toNNReal_zero,heatBCF_zero] using movingIntegral_hasDerivAt_zero _ hc

/-- The actual C1 Bochner integral has this same value derivative, since its
value projection was already proved equal to the actual heat integral. -/
theorem duhamel_value_hasDerivWithinAt_zero (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (q : ℝ → Space d →ᵇ Space d) (hq : Continuous q) (huc : ∀ s,UniformContinuous (q s))
    {M : ℝ} (hM : ∀ s, ‖q s‖ ≤ M) :
    HasDerivWithinAt (fun t => (duhamel d ν hν q huc t).val.1) (q 0) (Ici 0) 0 := by
  apply (valueDuhamel_hasDerivAt_zero d ν q hq huc).hasDerivWithinAt.congr_of_mem
  · intro t ht
    exact duhamel_value d ν hν q hq huc hM ht
  · exact left_mem_Ici

#print axioms valueDuhamel_hasDerivAt_zero
#print axioms duhamel_value_hasDerivWithinAt_zero
end KM.Analysis
