import KM.MildSpatialHolder
import KM.ParabolicData

/-! Discharging the initial derivative and nonlinear forcing Hölder
premises from the actual smooth compact initial datum and mild solution. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal ContDiff

/-- No regularity certificate is postulated: the derivative stored in u₀
is identified with the actual derivative of its smooth compact value. -/
theorem initial_derivative_holder (d : ℕ) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ x y : Space d,
      ‖u₀.val.2 x-u₀.val.2 y‖ ≤ H₀*‖x-y‖^α := by
  have he : (u₀.val.2 : Space d → Space d →L[ℝ] Space d) = fderiv ℝ u₀.val.1 := by
    funext x
    exact (u₀.property.2.2 x).fderiv.symm
  have hds : ContDiff ℝ ∞ (u₀.val.2 : Space d → Space d →L[ℝ] Space d) := by
    rw [he]
    exact hsmooth.fderiv_right (m := ∞) (by simp)
  have hdc : HasCompactSupport (u₀.val.2 : Space d → Space d →L[ℝ] Space d) := by
    rw [he]
    exact hcompact.fderiv (𝕜 := ℝ)
  obtain ⟨L,hL,hLip⟩ := smooth_compact_lipschitz hds hdc
  refine ⟨(2*‖u₀.val.2‖)^(1-α)*(L : ℝ)^α,by positivity,?_⟩
  exact bounded_lipschitz_holder u₀.val.2 hLip hα hα1

/-- The forcing's Hölder constant is common to every time, obtained from
actual path bounds. No differentiability of the drift is required. -/
theorem extendedForcing_holder_of_derivative_holder (d : ℕ)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (u : C1Path (E := Space d) T)
    {α H : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hH : 0 ≤ H)
    (hDu : ∀ t : Set.Icc (0 : ℝ) T, ∀ x y : Space d,
      ‖(u t).val.2 x-(u t).val.2 y‖ ≤ H*‖x-y‖^α)
    (s : ℝ) (x y : Space d) :
    ‖extendedForcing d f hLip hT u s x-extendedForcing d f hLip hT u s y‖ ≤
      (‖f‖*H+(L : ℝ)*‖u‖*((2*‖u‖)^(1-α)*‖u‖^α))*‖x-y‖^α := by
  let t : Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT s
  have hn : ‖u t‖ ≤ ‖u‖ := u.norm_coe_le_norm t
  have h₁ : ‖(u t).val.1‖ ≤ ‖u‖ := by
    rw [boundedC1_norm] at hn
    exact (le_max_left _ _).trans hn
  have h₂ : ‖(u t).val.2‖ ≤ ‖u‖ := by
    rw [boundedC1_norm] at hn
    exact (le_max_right _ _).trans hn
  change ‖nonlinearMap f (u t) x-nonlinearMap f (u t) y‖ ≤ _
  apply (nonlinearMap_holder f hLip (u t) hα hα1 hH (hDu t) x y).trans
  gcongr
  linarith

/-- The actual mild solution with smooth compact initial value has a
uniform spatial Hölder bound for both Du and its actual forcing. -/
theorem mildSolution_exists_spatial_holder (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) :
    ∃ Hdu Hf : ℝ, 0 ≤ Hdu ∧ 0 ≤ Hf ∧
      (∀ t : Set.Icc (0 : ℝ) T, ∀ x y : Space d,
        ‖(u t).val.2 x-(u t).val.2 y‖ ≤ Hdu*‖x-y‖^α) ∧
      (∀ s : ℝ, ∀ x y : Space d,
        ‖extendedForcing d f hLip hT u s x-extendedForcing d f hLip hT u s y‖ ≤
          Hf*‖x-y‖^α) := by
  obtain ⟨H₀,hH₀,hi⟩ := initial_derivative_holder d u₀ hsmooth hcompact hα hα1.le
  let Hdu := H₀+(GenericSmoothing.gradientHolderConstant d ν α*‖forcingPath f hLip u‖)*2/(1-α)
  have hdu₀ : 0 ≤ Hdu := by
    dsimp only [Hdu]
    have := GenericSmoothing.gradientHolderConstant_nonneg d ν α
    have : 0 < 1-α := sub_pos.mpr hα1
    positivity
  have hdu : ∀ t : Set.Icc (0 : ℝ) T, ∀ x y : Space d,
      ‖(u t).val.2 x-(u t).val.2 y‖ ≤ Hdu*‖x-y‖^α :=
    mildSolution_derivative_holder d ν hν f hLip hT hT1 u₀ u hu hα hα1 hi
  refine ⟨Hdu,‖f‖*Hdu+(L : ℝ)*‖u‖*((2*‖u‖)^(1-α)*‖u‖^α),hdu₀,by positivity,hdu,?_⟩
  exact extendedForcing_holder_of_derivative_holder d f hLip hT u hα hα1.le hdu₀ hdu

#print axioms initial_derivative_holder
#print axioms extendedForcing_holder_of_derivative_holder
#print axioms mildSolution_exists_spatial_holder
end KM.Analysis
