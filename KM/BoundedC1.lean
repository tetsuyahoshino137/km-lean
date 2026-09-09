import Mathlib

/-! The complete space underlying the parabolic fixed-point argument.
No PDE solution is assumed or constructed in this module. -/
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace KM.Analysis
open Filter Topology
open scoped BoundedContinuousFunction

theorem uniformContinuous_bcf_limit {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {f : ℕ → X →ᵇ Y} {g : X →ᵇ Y} (hf : ∀ n, UniformContinuous (f n))
    (ht : Tendsto f atTop (𝓝 g)) : UniformContinuous g := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp ht) (ε/3) (by positivity)).exists
  have hn' : dist g (f n) < ε/3 := by simpa only [dist_comm] using hn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp (hf n) (ε/3) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  have hx := (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := f n) x).trans_lt hn'
  have hy := (BoundedContinuousFunction.dist_coe_le_dist (f := f n) (g := g) y).trans_lt hn
  have hmid := hu hxy
  calc
    dist (g x) (g y) ≤ dist (g x) (f n x)+dist (f n x) (f n y)+dist (f n y) (g y) :=
      (dist_triangle (g x) (f n y) (g y)).trans
        (add_le_add_right (dist_triangle (g x) (f n x) (f n y)) _)
    _ < ε := by linarith

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev C1Pair := (E →ᵇ E) × (E →ᵇ (E →L[ℝ] E))

/-- The derivative is the actual Fréchet derivative, not free derivative data.
Both function and derivative are bounded and uniformly continuous. -/
def boundedC1Subspace : Submodule ℝ (C1Pair E) where
  carrier := {p | UniformContinuous p.1 ∧ UniformContinuous p.2 ∧
    ∀ x, HasFDerivAt p.1 (p.2 x) x}
  zero_mem' := ⟨uniformContinuous_const, uniformContinuous_const, fun x => hasFDerivAt_const 0 x⟩
  add_mem' := by
    intro p q hp hq
    exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, fun x => (hp.2.2 x).add (hq.2.2 x)⟩
  smul_mem' := by
    intro c p hp
    exact ⟨hp.1.const_smul c, hp.2.1.const_smul c, fun x => (hp.2.2 x).const_smul c⟩

theorem boundedC1Subspace_closed : IsClosed (boundedC1Subspace E : Set (C1Pair E)) := by
  letI : MetricSpace (C1Pair E) := inferInstance
  apply isSeqClosed_iff_isClosed.mp
  intro p q hp ht
  have hfun : Tendsto (fun n => (p n).1) atTop (𝓝 q.1) := continuous_fst.tendsto q |>.comp ht
  have hder : Tendsto (fun n => (p n).2) atTop (𝓝 q.2) := continuous_snd.tendsto q |>.comp ht
  refine ⟨uniformContinuous_bcf_limit (fun n => (hp n).1) hfun,
    uniformContinuous_bcf_limit (fun n => (hp n).2.1) hder, ?_⟩
  have hfu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hfun
  have hdu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hder
  exact hasFDerivAt_of_tendstoUniformly hdu (fun n x => (hp n).2.2 x) hfu.tendsto_at

abbrev BoundedC1 : Type _ := ↥(boundedC1Subspace E)

instance boundedC1_complete : CompleteSpace (BoundedC1 E) :=
  (boundedC1Subspace_closed E).completeSpace_coe

/-- The sum norm specified in the paper. The inherited Banach norm is the
equivalent maximum norm on the pair; both inequalities are proved below. -/
def c1Norm (u : BoundedC1 E) : ℝ := ‖u.val.1‖+‖u.val.2‖

theorem norm_le_c1Norm (u : BoundedC1 E) : ‖u.val‖ ≤ c1Norm E u := by
  change max ‖u.val.1‖ ‖u.val.2‖ ≤ ‖u.val.1‖+‖u.val.2‖
  have h₁ : 0 ≤ ‖u.val.1‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  have h₂ : 0 ≤ ‖u.val.2‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  exact max_le (by linarith) (by linarith)

theorem c1Norm_le_two_norm (u : BoundedC1 E) : c1Norm E u ≤ 2*‖u.val‖ := by
  change ‖u.val.1‖+‖u.val.2‖ ≤ 2*max ‖u.val.1‖ ‖u.val.2‖
  linarith [le_max_left ‖u.val.1‖ ‖u.val.2‖, le_max_right ‖u.val.1‖ ‖u.val.2‖]

#print axioms boundedC1Subspace_closed
#print axioms boundedC1_complete
end KM.Analysis
