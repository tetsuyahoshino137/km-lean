import KM.InitialHessian
import KM.MildHessianRegularity

/-! Global spatial Hessian regularity of the actual mild solution. All
forcing regularity and all integration-under-derivative steps are discharged. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal ContDiff

local instance solutionHessianNorm (d : ℕ) : NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem mildSolution_spatial_hessian (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u₀ : BoundedC1 (Space d))
    (hsmooth : ContDiff ℝ ∞ u₀.val.1) (hcompact : HasCompactSupport u₀.val.1)
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u₀ u)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧ ∀ t : Set.Icc (0 : ℝ) T,
      ContDiff ℝ 2 (u t).val.1 ∧ UniformContinuous (fderiv ℝ (u t).val.2) ∧
      (∀ x : Space d, ‖fderiv ℝ (u t).val.2 x‖ ≤ M) ∧
      (∀ x y : Space d, ‖fderiv ℝ (u t).val.2 x-fderiv ℝ (u t).val.2 y‖ ≤ H*‖x-y‖^β) := by
  let α := (β+1)/2
  have hβα : β < α := by dsimp only [α]; linarith
  have hα : 0 < α := hβ.trans hβα
  have hα1 : α < 1 := by dsimp only [α]; linarith
  obtain ⟨ψ₀,hψ₀,hD₀,H₀,hH₀,hhold₀⟩ := initial_hessian_data d u₀ hsmooth hcompact hβ.le hβ1.le
  obtain ⟨Hdu,Hf,hd₀,hf₀,hd,hf⟩ := mildSolution_exists_spatial_holder d ν hν f hLip hT hT1
    u₀ hsmooth hcompact u hu hα.le hα1
  let M := ‖ψ₀‖+duhamelHessianBoundConstant d ν α Hf*2/α
  let H := H₀+duhamelHessianHolderConstant d ν α β Hf*2/(α-β)
  have hC := duhamelHessianBoundConstant_nonneg d ν α hf₀
  have hHC := duhamelHessianHolderConstant_nonneg d ν α β hf₀
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; have : 0 < α-β := sub_pos.mpr hβα; positivity
  refine ⟨M,H,hM,hH,?_⟩
  intro t
  let G := nonlinearDuhamel d ν hν f hLip hT u (t : ℝ)
  have hc := extendedForcing_continuous d f hLip hT u
  have huc := extendedForcing_uniformContinuous d f hLip hT u
  have hb := extendedForcing_bound d f hLip hT u
  have hGD : ∀ x, HasFDerivAt G.val.2 (fderiv ℝ G.val.2 x) x := fun x =>
    (duhamel_gradient_hasFDerivAt d ν hν _ hc huc hb hα hα1.le hf₀ hf t.property.1 x).differentiableAt.hasFDerivAt
  have hGU : UniformContinuous (fderiv ℝ G.val.2) :=
    duhamel_hessian_uniformContinuous d ν hν _ hc huc hb hβ hβα hα1.le hf₀ hf t.property.1
  let ψ := fun x => probabilityConvolution (gaussianLaw d ν (Real.toNNReal t.val)) ψ₀ x+
    fderiv ℝ G.val.2 x
  have hψ : UniformContinuous ψ :=
    (convolution_uniformContinuous _ ψ₀ hψ₀).add hGU
  have hD : ∀ x, HasFDerivAt (u t).val.2 (ψ x) x := by
    intro x
    rw [mildSolution_c1_eq d ν hν f hLip hT u₀ u hu t]
    exact (heatC1_gradient_hasFDerivAt d ν (Real.toNNReal t.val) u₀ ψ₀ hD₀ x).add (hGD x)
  have he : fderiv ℝ (u t).val.2 = ψ := funext fun x => (hD x).fderiv
  refine ⟨boundedC1_contDiff_two_of_hessian d (u t) ψ hψ.continuous hD,?_,?_,?_⟩
  · rw [he]; exact hψ
  · intro x
    rw [he]
    have hg := duhamel_hessian_norm_le_uniform d ν hν _ hc huc hb hα hα1.le hf₀ hf
      t.property.1 (t.property.2.trans hT1) x
    exact (norm_add_le _ _).trans (add_le_add (convolution_norm_le _ ψ₀ x) hg)
  · intro x y
    rw [he]
    have h₀ := probabilityConvolution_holder d (gaussianLaw d ν (Real.toNNReal t.val)) ψ₀ hhold₀ x y
    have hg := duhamel_hessian_holder_uniform d ν hν _ hc huc hb hβ.le hβα hα1.le hf₀ hf
      t.property.1 (t.property.2.trans hT1) x y
    change ‖(_+_)-(_+_)‖ ≤ _
    rw [show ψ x-ψ y =
      (probabilityConvolution (gaussianLaw d ν (Real.toNNReal t.val)) ψ₀ x-
        probabilityConvolution (gaussianLaw d ν (Real.toNNReal t.val)) ψ₀ y)+
      (fderiv ℝ G.val.2 x-fderiv ℝ G.val.2 y) by dsimp only [ψ]; abel]
    exact (norm_add_le _ _).trans ((add_le_add h₀ hg).trans_eq (by dsimp only [H]; ring))

#print axioms mildSolution_spatial_hessian
end KM.Analysis
