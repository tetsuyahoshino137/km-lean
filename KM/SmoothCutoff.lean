import Mathlib

/-! Smooth compact cutoff on a fixed compact domain. This supplies the
global bounds on V used by the paper, independently of N and noise choices. -/
noncomputable section
namespace KM.Analysis
open Function Set
open scoped ContDiff NNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_support_global_bound {f : E → F} (hf : HasCompactSupport f)
    (hc : Continuous f) : ∃ M : ℝ, 0 < M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM, hb⟩ := (hf.isCompact.image hc).isBounded.exists_pos_norm_le
  refine ⟨M, hM, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hb (f x) ⟨x, hx, rfl⟩
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact hM.le

theorem smooth_compact_derivatives {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (k : ℕ) :
    UniformContinuous (iteratedFDeriv ℝ k f) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  have hc : Continuous (iteratedFDeriv ℝ k f) := hf.continuous_iteratedFDeriv (mod_cast le_top)
  have hs := hcompact.iteratedFDeriv (𝕜 := ℝ) k
  exact ⟨hs.uniformContinuous_of_continuous hc, compact_support_global_bound hs hc⟩

theorem smooth_compact_lipschitz {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) : ∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L f := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  obtain ⟨M, hM, hb⟩ := compact_support_global_bound (hcompact.fderiv (𝕜 := ℝ)) (hf.continuous_fderiv h1)
  refine ⟨⟨M, hM.le⟩, hM, lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable h1) ?_⟩
  intro x
  exact_mod_cast hb x

theorem exists_smooth_cutoff_extension (K : Set E) (hK : IsCompact K)
    (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ∃ V : E → F, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ EqOn V f K ∧
      ∀ k : ℕ, UniformContinuous (iteratedFDeriv ℝ k V) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x, ‖iteratedFDeriv ℝ k V x‖ ≤ M := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  let χ : ContDiffBump (0 : E) := ⟨R, R+1, hR, by linarith⟩
  let V : E → F := fun x => χ x • f x
  have hV : ContDiff ℝ ∞ V := χ.contDiff.smul hf
  have hs : HasCompactSupport V := χ.hasCompactSupport.smul_right
  refine ⟨V, hV, hs, ?_, fun k => smooth_compact_derivatives hV hs k⟩
  intro x hx
  have hχ : χ x = 1 := χ.one_of_mem_closedBall (by
    change dist x 0 ≤ R
    simpa only [dist_zero_right] using hb x hx)
  simp only [V, hχ, one_smul]

#print axioms exists_smooth_cutoff_extension

/-- The compact set is contained in an open set on which the extension agrees
exactly with the original smooth map, as required for the paper's cutoff. -/
theorem exists_smooth_cutoff_neighborhood (K : Set E) (hK : IsCompact K)
    (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ∃ V : E → F, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ EqOn V f U := by
  obtain ⟨R,hR,hb⟩ := hK.isBounded.exists_pos_norm_le
  let χ : ContDiffBump (0 : E) := ⟨R+1,R+2,by linarith,by linarith⟩
  let V : E → F := fun x => χ x • f x
  refine ⟨V,χ.contDiff.smul hf,χ.hasCompactSupport.smul_right,
    Metric.ball 0 (R+1),Metric.isOpen_ball,?_,?_⟩
  · intro x hx
    change dist x 0 < R+1
    rw [dist_zero_right]
    linarith [hb x hx]
  · intro x hx
    have hχ : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp only [V,hχ,one_smul]

#print axioms exists_smooth_cutoff_neighborhood
end KM.Analysis
