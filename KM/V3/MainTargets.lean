import KM.Corollary

noncomputable section

open MeasureTheory

namespace KM.V3

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- Games having two identical payoff rows for some player (Section 3.1). -/
def exceptionalGames : Set (BaseGame I A) := by
  classical
  exact {g | ∃ i, ∃ a a' : A i, a ≠ a' ∧ ∀ p : ActionProfile I A,
    g i (Function.update p i a) = g i (Function.update p i a')}

/-- Theorem 1, including the model's size assumptions and finite BNE existence. -/
def MainTheoremStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
    ∀ g : BaseGame I A, g ∉ exceptionalGames → OutcomeDeterminacy g

/-- Lemma 1 for a fixed finite model. The proof uses nonempty action sets. -/
def NullStatement [∀ i, Nonempty (A i)] : Prop := by
  classical
  exact volume (exceptionalGames (I := I) (A := A)) = 0

end KM.V3
