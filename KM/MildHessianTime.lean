import KM.MildSolutionHessian
import KM.HessianTimeIncrement
import KM.MildTimeDerivative

/-! Global temporal Hölder regularity of the actual mild solution's Hessian. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal ContDiff

local instance actualTimeHessianNorm (d : ℕ) : NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem mildSolution_hessian_time_holder (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Set.Icc (0 : ℝ) T) (h : ℝ)
      (hh : 0 ≤ h) (hth : (t : ℝ)+h ≤ T) (x : Space d),
      ‖fderiv ℝ (u ⟨(t : ℝ)+h,by constructor <;> linarith [t.property.1]⟩).val.2 x-
        fderiv ℝ (u t).val.2 x‖ ≤ C*h^(β/2) := by
  let α := (β+1)/2
  have hβα : β < α := by dsimp only [α]; linarith
  have hα : 0 < α := hβ.trans hβα
  have hα1 : α < 1 := by dsimp only [α]; linarith
  obtain ⟨M,H,hM,hH,hspatial⟩ := mildSolution_spatial_hessian d ν hν f hLip hT hT1
    u₀ hsmooth hcompact u hu hβ hβ1
  obtain ⟨Hdu,Hf,hd₀,hf₀,hd,hf⟩ := mildSolution_exists_spatial_holder d ν hν f hLip hT hT1
    u₀ hsmooth hcompact u hu hα.le hα1
  let C := H*(d : ℝ)^(β/2)*(ν : ℝ)^β+duhamelHessianBoundConstant d ν α Hf*2/α
  have hC : 0 ≤ C := by
    dsimp only [C]
    have := duhamelHessianBoundConstant_nonneg d ν α hf₀
    positivity
  refine ⟨C,hC,?_⟩
  intro t h hh hth x
  obtain ⟨htwo,huc,hb,hhold⟩ := hspatial t
  let ψ : Space d →ᵇ (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (u t).val.2) huc.continuous M hb
  have he : fderiv ℝ (u t).val.1 = ⇑(u t).val.2 :=
    funext fun y => ((u t).property.2.2 y).fderiv
  have hdiff : Differentiable ℝ (u t).val.2 := by
    rw [← he]
    exact (htwo.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : ∀ y, HasFDerivAt (u t).val.2 (ψ y) y := fun y => (hdiff y).hasFDerivAt
  have hc : Continuous (fun s => extendedForcing d f hLip hT u ((t : ℝ)+s)) :=
    (extendedForcing_continuous d f hLip hT u).comp (continuous_const.add continuous_id)
  exact c1_restart_hessian_increment d ν hν _ hc
    (fun s => extendedForcing_uniformContinuous d f hLip hT u ((t : ℝ)+s))
    (u t) _ ψ huc hD
    (fun s => extendedForcing_bound d f hLip hT u ((t : ℝ)+s))
    hh (by linarith [t.property.1]) hβ hβα.le hα1.le hf₀ hH
    (fun s => hf ((t : ℝ)+s)) hhold
    (mildSolution_restart_c1 d ν hν f hLip hT u₀ u hu t hh hth) x

#print axioms mildSolution_hessian_time_holder
end KM.Analysis
