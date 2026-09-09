import KM.ParabolicData
import KM.ParabolicNonlinearity

/-! The actual Banach and continuous-path spaces used for the mild equation.
The inherited norm is the maximum of the value/derivative sup norms. Its
comparison with the paper's sum norm is already proved in BoundedC1. -/
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace KM.Analysis
open scoped BoundedContinuousFunction Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

instance boundedC1_normedAddCommGroup : NormedAddCommGroup (BoundedC1 E) := by
  letI : Module ℝ (C1Pair E) := Prod.instModule
  exact Submodule.normedAddCommGroup (𝕜 := ℝ) (E := C1Pair E) (boundedC1Subspace E)

instance boundedC1_normedSpace : NormedSpace ℝ (BoundedC1 E) := by
  letI : Module ℝ (C1Pair E) := Prod.instModule
  exact Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := C1Pair E) (boundedC1Subspace E)

@[simp] theorem boundedC1_norm (u : BoundedC1 E) :
    ‖u‖ = max ‖u.val.1‖ ‖u.val.2‖ := by
  rw [← dist_zero_right]
  change max (dist u.val.1 0) (dist u.val.2 0) = _
  rw [← BoundedContinuousFunction.norm_def,← BoundedContinuousFunction.norm_def]

@[simp] theorem boundedC1_dist (u w : BoundedC1 E) :
    dist u w = max (dist u.val.1 w.val.1) (dist u.val.2 w.val.2) := rfl

/-- The pointwise nonlinear estimate implies a sup-norm estimate. The radius
bounds the actual derivative, not an independent field of the solution. -/
theorem nonlinearMap_sup_difference (f : E →ᵇ E) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (u w : BoundedC1 E) {R : ℝ}
    (hR : ‖w.val.2‖ ≤ R) :
    ‖nonlinearMap f u-nonlinearMap f w‖ ≤
      ‖f‖*‖u.val.2-w.val.2‖+(L : ℝ)*R*‖u.val.1-w.val.1‖ := by
  have hw0 : 0 ≤ ‖w.val.2‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  have hR0 : 0 ≤ R := hw0.trans hR
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  exact nonlinearMap_difference_bound f hLip u w hR

theorem nonlinearMap_dist_le (f : E →ᵇ E) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (u w : BoundedC1 E) {R : ℝ} (hR : ‖w‖ ≤ R) :
    dist (nonlinearMap f u) (nonlinearMap f w) ≤ (‖f‖+(L : ℝ)*R)*dist u w := by
  have hder : ‖w.val.2‖ ≤ R := by
    rw [boundedC1_norm] at hR
    exact (le_max_right _ _).trans hR
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have h1 : ‖u.val.1-w.val.1‖ ≤ dist u w := by
    rw [boundedC1_dist,← dist_eq_norm]
    exact le_max_left _ _
  have h2 : ‖u.val.2-w.val.2‖ ≤ dist u w := by
    apply (BoundedContinuousFunction.norm_le dist_nonneg).mpr
    intro x
    change ‖u.val.2 x-w.val.2 x‖ ≤ dist u w
    rw [← dist_eq_norm,boundedC1_dist]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans (le_max_right _ _)
  rw [dist_eq_norm]
  calc
    _ ≤ ‖f‖*‖u.val.2-w.val.2‖+(L : ℝ)*R*‖u.val.1-w.val.1‖ :=
      nonlinearMap_sup_difference f hLip u w hder
    _ ≤ ‖f‖*dist u w+(L : ℝ)*R*dist u w := by gcongr
    _ = _ := by ring

theorem nonlinearMap_continuous (f : E →ᵇ E) {L : ℝ≥0}
    (hLip : LipschitzWith L f) : Continuous (nonlinearMap f : BoundedC1 E → E →ᵇ E) := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [Metric.continuousAt_iff]
  intro ε hε
  let R := ‖u‖+1
  let C := ‖f‖+(L : ℝ)*R+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min 1 (ε/(2*C)),lt_min (by norm_num) (by positivity),?_⟩
  intro w hw
  have hd : dist w u < 1 := hw.trans_le (min_le_left _ _)
  have hδ : dist w u < ε/(2*C) := hw.trans_le (min_le_right _ _)
  have hnorm : ‖u‖ ≤ R := by dsimp [R]; linarith
  have h := nonlinearMap_dist_le f hLip w u hnorm
  apply h.trans_lt
  have hcoef : ‖f‖+(L : ℝ)*R < C := by dsimp [C]; linarith
  have hcoefle : ‖f‖+(L : ℝ)*R ≤ C := hcoef.le
  have hh := mul_le_mul_of_nonneg_right hcoefle (dist_nonneg (x := w) (y := u))
  have hε2 : C*dist w u < ε/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hδ
    nlinarith
  exact hh.trans_lt (hε2.trans (by linarith))

abbrev C1Path (T : ℝ) := C(Set.Icc (0 : ℝ) T,BoundedC1 E)

instance c1Path_complete (T : ℝ) : CompleteSpace (C1Path (E := E) T) := inferInstance

/-- For every continuous C1 path, the actual forcing is a continuous path
with values in bounded continuous functions. Uniform continuity in space
at each time follows separately from nonlinearMap_uniformContinuous. -/
def forcingPath (f : E →ᵇ E) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (u : C1Path (E := E) T) : C(Set.Icc (0 : ℝ) T,E →ᵇ E) :=
  ⟨fun t => nonlinearMap f (u t),(nonlinearMap_continuous f hLip).comp u.continuous⟩

#print axioms nonlinearMap_continuous
#print axioms c1Path_complete
end KM.Analysis
