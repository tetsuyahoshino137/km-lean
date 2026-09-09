import KM.Model
import KM.TotalVariation

/-!
# The exact outcome-determinacy target and its robustness consequence

`OutcomeDeterminacy` is a *proposition to be proved*, not an axiom.
`atMostOneRobust_of_outcomeDeterminacy` explicitly assumes that proposition.
It does not certify the construction, genericity, or finite BNE existence.
-/

noncomputable section

namespace KM

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

local instance corollaryDecidableEq : DecidableEq I := Classical.decEq I

namespace Elaboration

variable (E : Elaboration I A)

theorem outcome_isProbability (σ : E.Strategy) :
    IsProbability (E.outcomeMass σ) := ⟨E.outcome_nonneg σ, E.outcome_total σ⟩

def outcomeDistances : Set ℝ :=
  {r | ∃ σ σ' : E.Strategy, E.IsBNE σ ∧ E.IsBNE σ' ∧
    r = tv (E.outcomeMass σ) (E.outcomeMass σ')}

/-- The supremum itself, rather than a family of separate strict bounds. -/
def outcomeDiameter : ℝ := sSup E.outcomeDistances

theorem outcomeDistances_bddAbove : BddAbove E.outcomeDistances := by
  refine ⟨1, ?_⟩
  rintro r ⟨σ, σ', _, _, rfl⟩
  exact tv_le_one (E.outcome_isProbability σ) (E.outcome_isProbability σ')

theorem tv_le_outcomeDiameter {σ σ' : E.Strategy}
    (hσ : E.IsBNE σ) (hσ' : E.IsBNE σ') :
    tv (E.outcomeMass σ) (E.outcomeMass σ') ≤ E.outcomeDiameter :=
  le_csSup E.outcomeDistances_bddAbove ⟨σ, σ', hσ, hσ', rfl⟩

theorem outcomeDistances_nonempty (h : ∃ σ : E.Strategy, E.IsBNE σ) :
    E.outcomeDistances.Nonempty := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨tv (E.outcomeMass σ) (E.outcomeMass σ), σ, σ, hσ, hσ, rfl⟩

end Elaboration

/-- `def:robust`, quantified over *all countable-type* elaborations.
The permitted equilibrium depends on the elaboration. -/
def KMRobust (g : BaseGame I A) (a : ActionProfile I A) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ εbar : ℝ, 0 < εbar ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ εbar →
      ∀ E : Elaboration I A, E.IsEpsilonElaboration g ε →
        ∃ σ : E.Strategy, E.IsBNE σ ∧ 1 - δ ≤ E.outcomeMass σ a

/-- Exact nonvacuous target of `thm:outcome_determinacy` for a fixed game.
One finite elaboration works simultaneously for all pairs of its BNE.
The finite-game existence obligation is deliberately included explicitly. -/
def OutcomeDeterminacy (g : BaseGame I A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ ρ : ℝ, 0 < ρ →
    ∃ E : Elaboration I A,
      E.IsFinite ∧ E.IsEpsilonElaboration g ε ∧
      (∃ σ : E.Strategy, E.IsBNE σ) ∧ E.outcomeDiameter < ρ

/-- The logical implication proved in `thm:main`.
The manuscript's final self-reference is read as a reference to
`thm:outcome_determinacy`.  Its unproved premise remains visible here. -/
theorem atMostOneRobust_of_outcomeDeterminacy (g : BaseGame I A)
    (hdet : OutcomeDeterminacy g) :
    Set.Subsingleton {a : ActionProfile I A | KMRobust g a} := by
  intro a ha b hb
  by_contra hab
  obtain ⟨εa, hεa, hra⟩ := ha (1 / 4) (by norm_num)
  obtain ⟨εb, hεb, hrb⟩ := hb (1 / 4) (by norm_num)
  have hε : 0 < min εa εb := lt_min hεa hεb
  obtain ⟨E, _hfinite, helab, _hexists, hdiam⟩ :=
    hdet (min εa εb) hε (1 / 2) (by norm_num)
  obtain ⟨σ, hσ, hma⟩ := hra (min εa εb) hε (min_le_left _ _) E helab
  obtain ⟨σ', hσ', hmb⟩ := hrb (min εa εb) hε (min_le_right _ _) E helab
  have hprob := E.outcome_isProbability σ
  have hprob' := E.outcome_isProbability σ'
  have hpoints := two_coordinates_le_one hprob' hab
  have hcoordinate := coordinate_sub_le_tv hprob hprob' a
  have htv := (E.tv_le_outcomeDiameter hσ hσ').trans_lt hdiam
  linarith

#print axioms atMostOneRobust_of_outcomeDeterminacy

end KM
