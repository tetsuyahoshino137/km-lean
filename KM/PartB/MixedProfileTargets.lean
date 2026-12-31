import KM.V3.CorollaryTargets

/-!
# Robust mixed action profiles, for elaborations with finite type spaces

`KM/V3/CorollaryTargets.lean` contains the same definition and the same statement for
elaborations with countable type spaces.
-/

noncomputable section

namespace KM.PartB

open KM.V3

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- A mixed action profile is robust if the action distribution that it induces is robust.
Counterpart of `KM.V3.RobustMixedProfile`. -/
def FiniteRobustMixedProfile (g : BaseGame I A) (x : ∀ i, DiscreteProb (A i)) : Prop :=
  FiniteRobustDistribution g (independentAction I A x).mass

/-- At most one mixed action profile is robust in a generic game.
Counterpart of `KM.V3.RobustMixedProfileUniqueStatement`. -/
def FiniteRobustMixedProfileUniqueStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
    ∀ g : BaseGame I A, g ∉ exceptionalGames →
      ∀ x x' : (∀ i, DiscreteProb (A i)),
        FiniteRobustMixedProfile g x → FiniteRobustMixedProfile g x' →
          ∀ (i : I) (a : A i), x i a = x' i a

end KM.PartB
