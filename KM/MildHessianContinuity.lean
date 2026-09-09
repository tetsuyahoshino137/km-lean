import KM.MildHessianTime

/-! Time Hölder estimates imply actual time continuity, including both endpoints. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.Analysis
open scoped NNReal BoundedContinuousFunction ContDiff

local instance continuousTimeHessianNorm (d : ℕ) : NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

variable {G : Type*} [NormedAddCommGroup G]

theorem continuous_of_ordered_time_holder {T C γ : ℝ}
    (F : Set.Icc (0 : ℝ) T → G) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hh : ∀ s t : Set.Icc (0 : ℝ) T, (s : ℝ) ≤ t →
      ‖F t-F s‖ ≤ C*((t : ℝ)-(s : ℝ))^γ) : Continuous F := by
  have hb : ∀ s t, ‖F s-F t‖ ≤ C*(dist s t)^γ := by
    intro s t
    rcases le_total (s : ℝ) (t : ℝ) with h | h
    · have hhst := hh s t h
      rw [norm_sub_rev] at hhst
      simpa only [Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using hhst
    · simpa only [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)] using hh t s h
  have hholder : HolderWith ⟨C,hC⟩ ⟨γ,hγ.le⟩ F := by
    intro s t
    rw [edist_dist,edist_dist,← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (dist (F s) (F t)) ≤ ENNReal.ofReal C*ENNReal.ofReal (dist s t)^γ
    rw [ENNReal.ofReal_rpow_of_nonneg (x := dist s t) dist_nonneg hγ.le,← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using hb s t)
  exact (hholder.uniformContinuous hγ).continuous

theorem mildSolution_hessian_time_continuous (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    (x : Space d) : Continuous (fun t : Set.Icc (0 : ℝ) T => fderiv ℝ (u t).val.2 x) := by
  obtain ⟨C,hC,hb⟩ := mildSolution_hessian_time_holder d ν hν f hLip hT hT1
    u₀ hsmooth hcompact u hu (β := 1/2) (by norm_num) (by norm_num)
  apply continuous_of_ordered_time_holder
    (fun t : Set.Icc (0 : ℝ) T => fderiv ℝ (u t).val.2 x) hC (by norm_num : (0 : ℝ) < (1/2)/2)
  intro s t hst
  have hh : 0 ≤ (t : ℝ)-(s : ℝ) := sub_nonneg.mpr hst
  have hbound : (s : ℝ)+((t : ℝ)-(s : ℝ)) ≤ T := by linarith [t.property.2]
  have hi := hb s ((t : ℝ)-(s : ℝ)) hh hbound x
  have he : (⟨(s : ℝ)+((t : ℝ)-(s : ℝ)),by constructor <;> linarith [s.property.1]⟩ :
      Set.Icc (0 : ℝ) T) = t := by apply Subtype.ext; dsimp only; ring
  rw [he] at hi
  exact hi

#print axioms continuous_of_ordered_time_holder
#print axioms mildSolution_hessian_time_continuous
end KM.Analysis
