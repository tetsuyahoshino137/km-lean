import KM.MildTimeHolder
import KM.MildTimeDerivative
import KM.MildForcingHolder

/-! Time Hölder bounds for the actual mild solution and actual forcing.
The restart identity and all heat estimates are proved dependencies. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal ContDiff

theorem mildSolution_time_holder_of_spatial (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    {α Hdu : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hHdu : 0 ≤ Hdu)
    (hDu : ∀ t : Set.Icc (0 : ℝ) T, ∀ x y : Space d,
      ‖(u t).val.2 x-(u t).val.2 y‖ ≤ Hdu*‖x-y‖^α) :
    ∃ Cd Cv Cf : ℝ, 0 ≤ Cd ∧ 0 ≤ Cv ∧ 0 ≤ Cf ∧
      ∀ (t : Set.Icc (0 : ℝ) T) (h : ℝ) (hh : 0 ≤ h) (hth : (t : ℝ)+h ≤ T),
        let w := u ⟨(t : ℝ)+h,by constructor <;> linarith [t.property.1]⟩
        ‖w.val.2-(u t).val.2‖ ≤ Cd*h^(α/2) ∧
        ‖w.val.1-(u t).val.1‖ ≤ Cv*h^(α/2) ∧
        ‖nonlinearMap f w-nonlinearMap f (u t)‖ ≤ Cf*h^(α/2) := by
  let M := ‖forcingPath f hLip u‖
  let Hv := (2*‖u‖)^(1-α)*‖u‖^α
  let Cd := Hdu*(d : ℝ)^(α/2)*(ν : ℝ)^α+2*(Real.sqrt (d : ℝ)/(ν : ℝ))*M
  let Cv := Hv*(d : ℝ)^(α/2)*(ν : ℝ)^α+M
  let Cf := ‖f‖*Cd+(L : ℝ)*‖u‖*Cv
  have hM : 0 ≤ M := norm_nonneg _
  have hHv : 0 ≤ Hv := by dsimp only [Hv]; positivity
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  have hCv : 0 ≤ Cv := by dsimp only [Cv]; positivity
  refine ⟨Cd,Cv,Cf,hCd,hCv,by dsimp only [Cf]; positivity,?_⟩
  intro t h hh hth
  let w := u ⟨(t : ℝ)+h,by constructor <;> linarith [t.property.1]⟩
  have hh1 : h ≤ 1 := by linarith [t.property.1]
  have hn : ‖u t‖ ≤ ‖u‖ := u.norm_coe_le_norm t
  have h₁ : ‖(u t).val.1‖ ≤ ‖u‖ := by
    rw [boundedC1_norm] at hn
    exact (le_max_left _ _).trans hn
  have h₂ : ‖(u t).val.2‖ ≤ ‖u‖ := by
    rw [boundedC1_norm] at hn
    exact (le_max_right _ _).trans hn
  have hv : ∀ x y : Space d, ‖(u t).val.1 x-(u t).val.1 y‖ ≤ Hv*‖x-y‖^α := by
    intro x y
    apply (boundedC1_value_holder (u t) hα hα1 x y).trans
    dsimp only [Hv]
    gcongr
    linarith
  have hr := mildSolution_restart_c1 d ν hν f hLip hT u₀ u hu t hh hth
  have hc : Continuous (fun s => extendedForcing d f hLip hT u ((t : ℝ)+s)) :=
    (extendedForcing_continuous d f hLip hT u).comp (continuous_const.add continuous_id)
  have hd : ‖w.val.2-(u t).val.2‖ ≤ Cd*h^(α/2) :=
    c1_restart_derivative_increment d ν hν _ hc
      (fun s => extendedForcing_uniformContinuous d f hLip hT u ((t : ℝ)+s))
      (u t) w (fun s => extendedForcing_bound d f hLip hT u ((t : ℝ)+s))
      hh hh1 hα hα1 hHdu (hDu t) hr
  have hvb : ‖w.val.1-(u t).val.1‖ ≤ Cv*h^(α/2) :=
    c1_restart_value_increment d ν hν _ hc
      (fun s => extendedForcing_uniformContinuous d f hLip hT u ((t : ℝ)+s))
      (u t) w (fun s => extendedForcing_bound d f hLip hT u ((t : ℝ)+s))
      hh hh1 hα hα1 hHv hv hr
  refine ⟨hd,hvb,?_⟩
  apply (nonlinearMap_sup_difference f hLip w (u t) h₂).trans
  calc
    _ ≤ ‖f‖*(Cd*h^(α/2))+(L : ℝ)*‖u‖*(Cv*h^(α/2)) := by gcongr
    _ = _ := by dsimp only [Cf]; ring

/-- The only data are the actual smooth compact initial value, bounded
Lipschitz drift, and the actual mild solution. Its derivative Hölder bound
is derived rather than placed in the assumptions. -/
theorem mildSolution_exists_time_holder (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) :
    ∃ Cd Cv Cf : ℝ, 0 ≤ Cd ∧ 0 ≤ Cv ∧ 0 ≤ Cf ∧
      ∀ (t : Set.Icc (0 : ℝ) T) (h : ℝ) (hh : 0 ≤ h) (hth : (t : ℝ)+h ≤ T),
        let w := u ⟨(t : ℝ)+h,by constructor <;> linarith [t.property.1]⟩
        ‖w.val.2-(u t).val.2‖ ≤ Cd*h^(α/2) ∧
        ‖w.val.1-(u t).val.1‖ ≤ Cv*h^(α/2) ∧
        ‖nonlinearMap f w-nonlinearMap f (u t)‖ ≤ Cf*h^(α/2) := by
  obtain ⟨Hdu,Hf,hd₀,hf₀,hd,hf⟩ := mildSolution_exists_spatial_holder d ν hν f hLip hT hT1
    u₀ hsmooth hcompact u hu hα hα1
  exact mildSolution_time_holder_of_spatial d ν hν f hLip hT hT1 u₀ u hu hα hα1.le hd₀ hd

#print axioms mildSolution_time_holder_of_spatial
#print axioms mildSolution_exists_time_holder
end KM.Analysis
