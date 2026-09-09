import KM.MildTimeVectorRegularity
import KM.MildTimePairs
import KM.MildUniqueness

/-! The actual global classical solution and all global estimates needed
in the finite-noise comparison. This proves the smooth compact initial-data
special case used by the constructed payoff extension. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal ContDiff

local instance globalClassicalHessianNorm (d : ℕ) :
    NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- A conclusion collecting actual derivative bounds; this is never an
assumption in the final existence theorem below. The single constant is
common to all spatial points and all times. -/
def GlobalParabolicBounds (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u : C1Path (E := Space d) 1) (β C : ℝ) : Prop :=
  (∀ t x, ‖(u t).val.1 x‖ ≤ C ∧ ‖(u t).val.2 x‖ ≤ C ∧
    ‖fderiv ℝ (u t).val.2 x‖ ≤ C ∧ ‖parabolicTimeVector d ν f (u t) x‖ ≤ C) ∧
  (∀ t x y, ‖fderiv ℝ (u t).val.2 x-fderiv ℝ (u t).val.2 y‖ ≤ C*‖x-y‖^β ∧
    ‖parabolicTimeVector d ν f (u t) x-parabolicTimeVector d ν f (u t) y‖ ≤ C*‖x-y‖^β) ∧
  (∀ s t : Set.Icc (0 : ℝ) 1, ∀ x,
    ‖fderiv ℝ (u s).val.2 x-fderiv ℝ (u t).val.2 x‖ ≤ C*|(s : ℝ)-(t : ℝ)|^(β/2) ∧
    ‖parabolicTimeVector d ν f (u s) x-parabolicTimeVector d ν f (u t) x‖ ≤ C*|(s : ℝ)-(t : ℝ)|^(β/2) ∧
    ‖(u s).val.2 x-(u t).val.2 x‖ ≤ C*|(s : ℝ)-(t : ℝ)|^(β/2) ∧
    ‖(u s).val.1 x-(u t).val.1 x‖ ≤ C*|(s : ℝ)-(t : ℝ)|^(β/2))

theorem mildSolution_global_parabolic_bounds (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) 1) (hu : IsMildSolution d ν f hLip (by norm_num) u₀ u)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ GlobalParabolicBounds d ν f u β C := by
  obtain ⟨M,Hm,hM,hHm,hsp⟩ := mildSolution_spatial_hessian d ν hν f hLip (by norm_num) le_rfl
    u₀ hsmooth hcompact u hu hβ hβ1
  obtain ⟨Ht,hHt,hHTime⟩ := mildSolution_hessian_time_pairs d ν hν f hLip (by norm_num) le_rfl
    u₀ hsmooth hcompact u hu hβ hβ1
  obtain ⟨B,hB,hbound⟩ := mildSolution_timeVector_bound d ν hν f hLip (by norm_num) le_rfl
    u₀ hsmooth hcompact u hu
  obtain ⟨Us,hUs,hUSpace⟩ := mildSolution_timeVector_spatial_holder d ν hν f hLip (by norm_num) le_rfl
    u₀ hsmooth hcompact u hu hβ hβ1
  obtain ⟨Ut,hUt,hUTime⟩ := mildSolution_timeVector_time_holder d ν hν f hLip (by norm_num) le_rfl
    u₀ hsmooth hcompact u hu hβ hβ1
  obtain ⟨Cd,Cv,Cf,hCd,hCv,hCf,hDV⟩ := mildSolution_value_gradient_forcing_time_pairs d ν hν f hLip
    (by norm_num) le_rfl u₀ hsmooth hcompact u hu hβ.le hβ1
  let C := ‖u‖+M+Hm+Ht+B+Us+Ut+Cd+Cv
  have hnorm : 0 ≤ ‖u‖ := norm_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have huC : ‖u‖ ≤ C := by dsimp [C]; linarith
  have hMC : M ≤ C := by dsimp [C]; linarith
  have hHmC : Hm ≤ C := by dsimp [C]; linarith
  have hHtC : Ht ≤ C := by dsimp [C]; linarith
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hUsC : Us ≤ C := by dsimp [C]; linarith
  have hUtC : Ut ≤ C := by dsimp [C]; linarith
  have hCdC : Cd ≤ C := by dsimp [C]; linarith
  have hCvC : Cv ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_,?_,?_⟩
  · intro t x
    have hn := u.norm_coe_le_norm t
    rw [boundedC1_norm] at hn
    exact ⟨((u t).val.1.norm_coe_le_norm x).trans (((le_max_left _ _).trans hn).trans huC),
      ((u t).val.2.norm_coe_le_norm x).trans (((le_max_right _ _).trans hn).trans huC),
      ((hsp t).2.2.1 x).trans hMC,(hbound t x).trans hBC⟩
  · intro t x y
    exact ⟨((hsp t).2.2.2 x y).trans (mul_le_mul_of_nonneg_right hHmC (Real.rpow_nonneg (norm_nonneg _) _)),
      (hUSpace t x y).trans (mul_le_mul_of_nonneg_right hUsC (Real.rpow_nonneg (norm_nonneg _) _))⟩
  · intro s t x
    have ht := time_pairs_of_increments
      (fun r : Set.Icc (0 : ℝ) 1 => parabolicTimeVector d ν f (u r) x)
      (fun r h hh hr => hUTime r h hh hr x) s t
    have hd : ‖(u s).val.2 x-(u t).val.2 x‖ ≤ Cd*|(s : ℝ)-(t : ℝ)|^(β/2) :=
      (((u s).val.2-(u t).val.2).norm_coe_le_norm x).trans (hDV s t).1
    have hv : ‖(u s).val.1 x-(u t).val.1 x‖ ≤ Cv*|(s : ℝ)-(t : ℝ)|^(β/2) :=
      (((u s).val.1-(u t).val.1).norm_coe_le_norm x).trans (hDV s t).2.1
    have hp : 0 ≤ |(s : ℝ)-(t : ℝ)|^(β/2) := Real.rpow_nonneg (abs_nonneg _) _
    exact ⟨(hHTime s t x).trans (mul_le_mul_of_nonneg_right hHtC hp),
      ht.trans (mul_le_mul_of_nonneg_right hUtC hp),
      hd.trans (mul_le_mul_of_nonneg_right hCdC hp),hv.trans (mul_le_mul_of_nonneg_right hCvC hp)⟩

/-- Actual global classical existence for the smooth compact initial data
used by the manuscript's payoff cutoff. The same one solution works for
every Hölder exponent. Uniqueness is among all continuous C1 mild solutions.
No spatial, heat, PDE, or implementation certificate is an input. -/
theorem exists_global_classical_mildSolution (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1) :
    ∃ u : C1Path (E := Space d) 1,
      IsMildSolution d ν f hLip (by norm_num) u₀ u ∧
      u ⟨0,by norm_num⟩ = u₀ ∧
      (∀ t, ContDiff ℝ 2 (u t).val.1) ∧
      (∀ t x, HasDerivWithinAt (fun s : ℝ => (extendC1Path d (by norm_num) u s).val.1 x)
        (parabolicTimeVector d ν f (u t) x) (Set.Icc (0 : ℝ) 1) (t : ℝ)) ∧
      (∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ, 0 ≤ C ∧ GlobalParabolicBounds d ν f u β C) ∧
      (∀ w : C1Path (E := Space d) 1, IsMildSolution d ν f hLip (by norm_num) u₀ w → w = u) := by
  obtain ⟨u,hu,huniq⟩ := exists_unique_global_mildSolution d ν hν f hLip u₀
  obtain ⟨M,H,hM,hH,hsp⟩ := mildSolution_spatial_hessian d ν hν f hLip (by norm_num) le_rfl
    u₀ hsmooth hcompact u hu (β := 1/2) (by norm_num) (by norm_num)
  refine ⟨u,hu,mildSolution_initial d ν hν f hLip (by norm_num) u₀ u hu,
    fun t => (hsp t).1,?_,?_,huniq⟩
  · exact mildSolution_actual_classical d ν hν f hLip (by norm_num) le_rfl u₀ hsmooth hcompact u hu
  · intro β hβ hβ1
    exact mildSolution_global_parabolic_bounds d ν hν f hLip u₀ hsmooth hcompact u hu hβ hβ1

#print axioms mildSolution_global_parabolic_bounds
#print axioms exists_global_classical_mildSolution
end KM.Analysis
