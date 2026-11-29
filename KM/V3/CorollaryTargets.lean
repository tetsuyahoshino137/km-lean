import KM.V3.MainTargets

noncomputable section

namespace KM.V3

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- Section 3.3, Definition of a robust action distribution. -/
def RobustDistribution (g : BaseGame I A) (μ : ActionProfile I A → ℝ) : Prop := by
  classical
  exact IsProbability μ ∧
    ∀ δ : ℝ, 0 < δ → ∃ εbar : ℝ, 0 < εbar ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εbar →
        ∀ E : Elaboration I A, E.IsEpsilonElaboration g ε →
          ∃ σ : E.Strategy, E.IsBNE σ ∧ tv (E.outcomeMass σ) μ ≤ δ

/-- The footnote to Corollary 1 restricts the quantifier over elaborations. -/
def FiniteRobustDistribution (g : BaseGame I A) (μ : ActionProfile I A → ℝ) : Prop := by
  classical
  exact IsProbability μ ∧
    ∀ δ : ℝ, 0 < δ → ∃ εbar : ℝ, 0 < εbar ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εbar →
        ∀ E : Elaboration I A, E.IsFinite → E.IsEpsilonElaboration g ε →
          ∃ σ : E.Strategy, E.IsBNE σ ∧ tv (E.outcomeMass σ) μ ≤ δ

/-- A mixed action profile is robust when its induced product law is robust. -/
def RobustMixedProfile (g : BaseGame I A) (x : ∀ i, DiscreteProb (A i)) : Prop :=
  RobustDistribution g (independentAction I A x).mass

/-- The strong form in the footnote to Corollary 1. -/
def FiniteRobustDistributionUniqueStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
    ∀ g : BaseGame I A, g ∉ exceptionalGames →
      ∀ μ μ' : ActionProfile I A → ℝ,
        FiniteRobustDistribution g μ → FiniteRobustDistribution g μ' → μ = μ'

/-- Corollary 1, first sentence. -/
def RobustDistributionUniqueStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
    ∀ g : BaseGame I A, g ∉ exceptionalGames →
      ∀ μ μ' : ActionProfile I A → ℝ,
        RobustDistribution g μ → RobustDistribution g μ' → μ = μ'

/-- Corollary 1, second sentence, as equality of every marginal probability. -/
def RobustMixedProfileUniqueStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
    ∀ g : BaseGame I A, g ∉ exceptionalGames →
      ∀ x x' : (∀ i, DiscreteProb (A i)),
        RobustMixedProfile g x → RobustMixedProfile g x' →
          ∀ (i : I) (a : A i), x i a = x' i a

end KM.V3
