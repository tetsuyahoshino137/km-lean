import KM.BoundedC1
import KM.PayoffExtension
import KM.FeedbackDrift
import KM.HeatTime

/-! Actual initial data and coordinate transport for the parabolic problem.
Only the original game's constructed cutoff is used; a PDE solution is not
assumed here. -/
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace KM.Analysis
open scoped BoundedContinuousFunction ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

def smoothCompactBCF (V : E → E) (hV : ContDiff ℝ ∞ V) (hs : HasCompactSupport V) : E →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup V hV.continuous
    (compact_support_global_bound hs hV.continuous).choose
    (compact_support_global_bound hs hV.continuous).choose_spec.2

def smoothCompactDerivativeBCF (V : E → E) (hV : ContDiff ℝ ∞ V)
    (hs : HasCompactSupport V) : E →ᵇ (E →L[ℝ] E) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ V)
    (hV.continuous_fderiv (mod_cast le_top))
    (compact_support_global_bound (hs.fderiv (𝕜 := ℝ))
      (hV.continuous_fderiv (mod_cast le_top))).choose
    (compact_support_global_bound (hs.fderiv (𝕜 := ℝ))
      (hV.continuous_fderiv (mod_cast le_top))).choose_spec.2

/-- The derivative component is definitionally the actual Fréchet derivative. -/
def smoothCompactC1 (V : E → E) (hV : ContDiff ℝ ∞ V) (hs : HasCompactSupport V) :
    BoundedC1 E :=
  ⟨(smoothCompactBCF V hV hs,smoothCompactDerivativeBCF V hV hs),
    hs.uniformContinuous_of_continuous hV.continuous,
    (hs.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous
      (hV.continuous_fderiv (mod_cast le_top)),
    fun x => (hV.differentiable (mod_cast le_top) x).hasFDerivAt⟩

@[simp] theorem smoothCompactC1_value (V : E → E) (hV : ContDiff ℝ ∞ V)
    (hs : HasCompactSupport V) (x : E) : (smoothCompactC1 V hV hs).val.1 x = V x := rfl

@[simp] theorem smoothCompactC1_derivative (V : E → E) (hV : ContDiff ℝ ∞ V)
    (hs : HasCompactSupport V) (x : E) :
    (smoothCompactC1 V hV hs).val.2 x = fderiv ℝ V x := rfl

section Coordinates
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def conjugateMap (e : E ≃ₗᵢ[ℝ] F) (f : E → E) : F → F := fun x => e (f (e.symm x))

theorem conjugateMap_lipschitz (e : E ≃ₗᵢ[ℝ] F) {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) : LipschitzWith L (conjugateMap e f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [conjugateMap,e.dist_map,e.symm.dist_map] using hf.dist_le_mul (e.symm x) (e.symm y)

theorem conjugateMap_norm (e : E ≃ₗᵢ[ℝ] F) (f : E → E) (x : F) :
    ‖conjugateMap e f x‖ = ‖f (e.symm x)‖ := e.norm_map _

theorem conjugateMap_smooth (e : E ≃ₗᵢ[ℝ] F) {f : E → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (conjugateMap e f) :=
  e.toContinuousLinearEquiv.contDiff.comp (hf.comp e.symm.toContinuousLinearEquiv.contDiff)

theorem conjugateMap_compactSupport (e : E ≃ₗᵢ[ℝ] F) {f : E → E}
    (hf : HasCompactSupport f) : HasCompactSupport (conjugateMap e f) := by
  have hh : HasCompactSupport (f ∘ e.symm) := hf.comp_homeomorph e.symm.toHomeomorph
  exact hh.comp_left (map_zero e)
end Coordinates

section Game
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]

def payoffCoordinates : PayoffSpace I A ≃ₗᵢ[ℝ] Space (Fintype.card (PayoffCoordinate I A)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (PayoffCoordinate I A))

/-- The original player/action coordinates are transported by an isometry,
so Euclidean Lipschitz and global gradient estimates do not gain a dimension
factor merely from changing the index type to Fin d. -/
theorem exists_payoff_c1_data (g : BaseGame I A) :
    ∃ u₀ : BoundedC1 (Space (Fintype.card (PayoffCoordinate I A))),
      ContDiff ℝ ∞ u₀.val.1 ∧ HasCompactSupport u₀.val.1 ∧
      (∀ z, BlockSimplexes z → u₀.val.1 (payoffCoordinates z) = payoffCoordinates (payoffPolynomial g z)) ∧
      (∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L u₀.val.1) ∧
      ∀ k : ℕ, UniformContinuous (iteratedFDeriv ℝ k u₀.val.1) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x, ‖iteratedFDeriv ℝ k u₀.val.1 x‖ ≤ M := by
  obtain ⟨V,hV,hs,heq,⟨L,hL,hLip⟩,_⟩ := exists_payoff_extension g
  let e := payoffCoordinates (I := I) (A := A)
  let W := conjugateMap e V
  have hW : ContDiff ℝ ∞ W := conjugateMap_smooth e hV
  have hWs : HasCompactSupport W := conjugateMap_compactSupport e hs
  refine ⟨smoothCompactC1 W hW hWs,hW,hWs,?_,
    ⟨L,hL,conjugateMap_lipschitz e hLip⟩,fun k => smooth_compact_derivatives hW hWs k⟩
  intro z hz
  change e (V (e.symm (e z))) = e (payoffPolynomial g z)
  rw [e.symm_apply_apply,heq z hz]

end Game
#print axioms smoothCompactC1
#print axioms exists_payoff_c1_data
end KM.Analysis
