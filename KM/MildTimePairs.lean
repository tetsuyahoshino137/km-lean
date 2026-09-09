import KM.MildSolutionTimeHolder
import KM.MildHessianContinuity

/-! Unordered time pairs for the actual solution estimates, in the form
used by the finite-noise consistency theorem. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal ContDiff

local instance pairsHessianNorm (d : ℕ) : NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

variable {G : Type*} [NormedAddCommGroup G]

theorem time_pairs_of_increments {T C γ : ℝ} (F : Set.Icc (0 : ℝ) T → G)
    (hh : ∀ (s : Set.Icc (0 : ℝ) T) (h : ℝ) (hh : 0 ≤ h) (hsh : (s : ℝ)+h ≤ T),
      ‖F ⟨(s : ℝ)+h,by constructor <;> linarith [s.property.1]⟩-F s‖ ≤ C*h^γ)
    (s t : Set.Icc (0 : ℝ) T) : ‖F s-F t‖ ≤ C*|(s : ℝ)-(t : ℝ)|^γ := by
  have ho (a b : Set.Icc (0 : ℝ) T) (hab : (a : ℝ) ≤ b) :
      ‖F b-F a‖ ≤ C*((b : ℝ)-(a : ℝ))^γ := by
    have hnon := sub_nonneg.mpr hab
    have hbound : (a : ℝ)+((b : ℝ)-(a : ℝ)) ≤ T := by linarith [b.property.2]
    have h := hh a ((b : ℝ)-(a : ℝ)) hnon hbound
    have he : (⟨(a : ℝ)+((b : ℝ)-(a : ℝ)),by constructor <;> linarith [a.property.1]⟩ :
        Set.Icc (0 : ℝ) T) = b := by apply Subtype.ext; dsimp only; ring
    rw [he] at h
    exact h
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,norm_sub_rev]
    exact ho s t h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ho t s h

theorem mildSolution_hessian_time_pairs (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : Set.Icc (0 : ℝ) T, ∀ x : Space d,
      ‖fderiv ℝ (u s).val.2 x-fderiv ℝ (u t).val.2 x‖ ≤ C*|(s : ℝ)-(t : ℝ)|^(β/2) := by
  obtain ⟨C,hC,hb⟩ := mildSolution_hessian_time_holder d ν hν f hLip hT hT1
    u₀ hsmooth hcompact u hu hβ hβ1
  refine ⟨C,hC,?_⟩
  intro s t x
  exact time_pairs_of_increments (fun r : Set.Icc (0 : ℝ) T => fderiv ℝ (u r).val.2 x)
    (fun r h hh hr => hb r h hh hr x) s t

theorem mildSolution_value_gradient_forcing_time_pairs (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) :
    ∃ Cd Cv Cf : ℝ, 0 ≤ Cd ∧ 0 ≤ Cv ∧ 0 ≤ Cf ∧
      ∀ s t : Set.Icc (0 : ℝ) T,
        ‖(u s).val.2-(u t).val.2‖ ≤ Cd*|(s : ℝ)-(t : ℝ)|^(α/2) ∧
        ‖(u s).val.1-(u t).val.1‖ ≤ Cv*|(s : ℝ)-(t : ℝ)|^(α/2) ∧
        ‖nonlinearMap f (u s)-nonlinearMap f (u t)‖ ≤ Cf*|(s : ℝ)-(t : ℝ)|^(α/2) := by
  obtain ⟨Cd,Cv,Cf,hd,hv,hf,hb⟩ := mildSolution_exists_time_holder d ν hν f hLip hT hT1
    u₀ hsmooth hcompact u hu hα hα1
  refine ⟨Cd,Cv,Cf,hd,hv,hf,?_⟩
  intro s t
  exact ⟨time_pairs_of_increments (fun r : Set.Icc (0 : ℝ) T => (u r).val.2)
      (fun r h hh hr => (hb r h hh hr).1) s t,
    time_pairs_of_increments (fun r : Set.Icc (0 : ℝ) T => (u r).val.1)
      (fun r h hh hr => (hb r h hh hr).2.1) s t,
    time_pairs_of_increments (fun r : Set.Icc (0 : ℝ) T => nonlinearMap f (u r))
      (fun r h hh hr => (hb r h hh hr).2.2) s t⟩

#print axioms mildSolution_hessian_time_pairs
#print axioms mildSolution_value_gradient_forcing_time_pairs
end KM.Analysis
