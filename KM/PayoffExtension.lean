import KM.SmoothCutoff
import KM.Targets
import KM.Regularization

/-! The actual many-player multilinear payoff map and its fixed smooth
compact cutoff; source 382–400 and 903–909. -/
noncomputable section
namespace KM.Analysis
open scoped BigOperators ContDiff NNReal
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance payoffExtensionDecidableEq : DecidableEq I := Classical.decEq I

abbrev PayoffCoordinate (I : Type) (A : I → Type) := (i : I) × A i
abbrev PayoffSpace (I : Type) (A : I → Type) := EuclideanSpace ℝ (PayoffCoordinate I A)

def payoffPolynomial (g : BaseGame I A) (z : PayoffSpace I A) : PayoffSpace I A :=
  WithLp.toLp 2 (fun c => ∑ a : OpponentProfile A c.1,
    g c.1 (combineAction c.1 c.2 a) * ∏ j : {j : I // j ≠ c.1}, z ⟨j, a j⟩)

theorem payoffPolynomial_smooth (g : BaseGame I A) : ContDiff ℝ ∞ (payoffPolynomial g) := by
  apply (contDiff_piLp 2).mpr
  intro c
  change ContDiff ℝ ∞ (fun z : PayoffSpace I A => ∑ a : OpponentProfile A c.1,
    g c.1 (combineAction c.1 c.2 a) * ∏ j : {j : I // j ≠ c.1}, z ⟨j, a j⟩)
  fun_prop

def payoffCube : Set (PayoffSpace I A) :=
  WithLp.toLp 2 '' {z : PayoffCoordinate I A → ℝ | ∀ c, z c ∈ Set.Icc 0 1}

theorem payoffCube_compact : IsCompact (payoffCube (I := I) (A := A)) := by
  have hc : IsCompact {z : PayoffCoordinate I A → ℝ | ∀ c, z c ∈ Set.Icc 0 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  exact hc.image (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (n := 0)).continuous

def BlockSimplexes (z : PayoffSpace I A) : Prop :=
  ∀ i, Regularization.Simplex (fun a => z ⟨i, a⟩)

theorem blockSimplexes_mem_cube {z : PayoffSpace I A} (hz : BlockSimplexes z) : z ∈ payoffCube := by
  classical
  refine ⟨WithLp.ofLp z, ?_, rfl⟩
  intro c
  refine ⟨(hz c.1).1 c.2, ?_⟩
  have h := Finset.single_le_sum (f := fun a => z ⟨c.1, a⟩)
    (fun a _ => (hz c.1).1 a) (Finset.mem_univ c.2)
  simpa only [(hz c.1).2] using h

theorem exists_payoff_extension_neighborhood (g : BaseGame I A) :
    ∃ V : PayoffSpace I A → PayoffSpace I A, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      (∃ U : Set (PayoffSpace I A), IsOpen U ∧
        (∀ z, BlockSimplexes z → z ∈ U) ∧ Set.EqOn V (payoffPolynomial g) U) ∧
      (∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L V) ∧
      ∀ k : ℕ, UniformContinuous (iteratedFDeriv ℝ k V) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x, ‖iteratedFDeriv ℝ k V x‖ ≤ M := by
  obtain ⟨V,hV,hs,U,hU,hsub,heq⟩ := exists_smooth_cutoff_neighborhood payoffCube
    payoffCube_compact (payoffPolynomial g) (payoffPolynomial_smooth g)
  exact ⟨V,hV,hs,⟨U,hU,fun z hz => hsub (blockSimplexes_mem_cube hz),heq⟩,
    smooth_compact_lipschitz hV hs,fun k => smooth_compact_derivatives hV hs k⟩

/-- V is selected from g before N, ν, or implementation precision appears.
The multilinear opponent-payoff polynomial is preserved on the entire product
of mixed-action simplexes. Correlation across opponents is retained later by
taking their coordinate product inside the common-path expectation. -/
theorem exists_payoff_extension (g : BaseGame I A) :
    ∃ V : PayoffSpace I A → PayoffSpace I A, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      (∀ z, BlockSimplexes z → V z = payoffPolynomial g z) ∧
      (∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L V) ∧
      ∀ k : ℕ, UniformContinuous (iteratedFDeriv ℝ k V) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x, ‖iteratedFDeriv ℝ k V x‖ ≤ M := by
  obtain ⟨V,hV,hs,⟨U,hU,hsub,heq⟩,hLip,hder⟩ := exists_payoff_extension_neighborhood g
  exact ⟨V,hV,hs,fun z hz => heq (hsub z hz),hLip,hder⟩

#print axioms payoffPolynomial_smooth
#print axioms exists_payoff_extension
end KM.Analysis
