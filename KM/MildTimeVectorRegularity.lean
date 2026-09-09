import KM.ParabolicTimeVector
import KM.MildHessianContinuity
import KM.MildSolutionTimeHolder

/-! Actual classical time derivative and its global regularity for the
actual mild solution with smooth compact initial datum. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal ContDiff

local instance actualTimeVectorHessianNorm (d : ℕ) :
    NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem mildSolution_actual_classical (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    (t : Set.Icc (0 : ℝ) T) (x : Space d) :
    HasDerivWithinAt (fun s : ℝ => (extendC1Path d hT u s).val.1 x)
      (parabolicTimeVector d ν f (u t) x) (Set.Icc (0 : ℝ) T) (t : ℝ) := by
  obtain ⟨M,H,hM,hH,hsp⟩ := mildSolution_spatial_hessian d ν hν f hLip hT hT1 u₀
    hsmooth hcompact u hu (β := 1/2) (by norm_num) (by norm_num)
  have hUC : ∀ r, UniformContinuous (fderiv ℝ (fderiv ℝ (u r).val.1)) := by
    intro r
    rw [← boundedC1_gradient_eq_fderiv (u r)]
    exact (hsp r).2.1
  have hB : ∀ r, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ (u r).val.1) x‖ ≤ M := by
    intro r
    rw [← boundedC1_gradient_eq_fderiv (u r)]
    exact ⟨M,hM,(hsp r).2.2.1⟩
  have htime : Continuous (fun r : Set.Icc (0 : ℝ) T => fderiv ℝ (fderiv ℝ (u r).val.1) x) := by
    simp_rw [← boundedC1_gradient_eq_fderiv]
    exact mildSolution_hessian_time_continuous d ν hν f hLip hT hT1 u₀ hsmooth hcompact u hu x
  rw [parabolicTimeVector_eq]
  exact mildSolution_classical_within_of_spatial_regularity d ν hν f hLip hT u₀ u hu
    (fun r => (hsp r).1) hUC hB x htime t

theorem mildSolution_timeVector_bound (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, ‖parabolicTimeVector d ν f (u t) x‖ ≤ B := by
  obtain ⟨M,H,hM,hH,hsp⟩ := mildSolution_spatial_hessian d ν hν f hLip hT hT1 u₀
    hsmooth hcompact u hu (β := 1/2) (by norm_num) (by norm_num)
  refine ⟨((ν : ℝ)^2/2)*(d : ℝ)*M+‖f‖*‖u‖,by positivity,?_⟩
  intro t x
  apply (parabolicTimeVector_bound d ν f (u t) (hsp t).2.2.1 x).trans
  have hn := u.norm_coe_le_norm t
  rw [boundedC1_norm] at hn
  exact add_le_add_left (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hn) (norm_nonneg _)) _

theorem mildSolution_timeVector_spatial_holder (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t x y,
      ‖parabolicTimeVector d ν f (u t) x-parabolicTimeVector d ν f (u t) y‖ ≤ H*‖x-y‖^β := by
  obtain ⟨M,Hm,hM,hHm,hsp⟩ := mildSolution_spatial_hessian d ν hν f hLip hT hT1 u₀
    hsmooth hcompact u hu hβ hβ1
  obtain ⟨Hd,Hf,hHd,hHf,hDu,hForce⟩ := mildSolution_exists_spatial_holder d ν hν f hLip hT hT1
    u₀ hsmooth hcompact u hu hβ.le hβ1
  refine ⟨((ν : ℝ)^2/2)*(d : ℝ)*Hm+Hf,by positivity,?_⟩
  intro t x y
  apply parabolicTimeVector_spatial_holder d ν f (u t) (hsp t).2.2.2 _ x y
  intro a b
  simpa only [extendedForcing_at_mem] using hForce (t : ℝ) a b

theorem mildSolution_timeVector_time_holder (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Set.Icc (0 : ℝ) T) (h : ℝ)
      (hh : 0 ≤ h) (hth : (t : ℝ)+h ≤ T) (x : Space d),
      ‖parabolicTimeVector d ν f (u ⟨(t : ℝ)+h,by constructor <;> linarith [t.property.1]⟩) x-
        parabolicTimeVector d ν f (u t) x‖ ≤ C*h^(β/2) := by
  obtain ⟨Hm,hHm,hHess⟩ := mildSolution_hessian_time_holder d ν hν f hLip hT hT1 u₀
    hsmooth hcompact u hu hβ hβ1
  obtain ⟨Cd,Cv,Cf,hCd,hCv,hCf,hTime⟩ := mildSolution_exists_time_holder d ν hν f hLip hT hT1
    u₀ hsmooth hcompact u hu hβ.le hβ1
  refine ⟨((ν : ℝ)^2/2)*(d : ℝ)*Hm+Cf,by positivity,?_⟩
  intro t h hh hth x
  exact parabolicTimeVector_increment d ν f (u t) _ (hHess t h hh hth) (hTime t h hh hth).2.2 x

#print axioms mildSolution_actual_classical
#print axioms mildSolution_timeVector_bound
#print axioms mildSolution_timeVector_spatial_holder
#print axioms mildSolution_timeVector_time_holder
end KM.Analysis
