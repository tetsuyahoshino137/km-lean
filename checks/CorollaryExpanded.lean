import KM

noncomputable section

namespace KM.V3.CorollaryAudit

open Classical

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

-- Independently spell out the quantifiers, including the endpoints of both bounds.
example (g : BaseGame I A) (μ : ActionProfile I A → ℝ) :
    RobustDistribution g μ ↔
    ((∀ a, 0 ≤ μ a) ∧ (∑ a, μ a) = 1) ∧
      ∀ δ > (0 : ℝ), ∃ b > (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ b →
        ∀ E : Elaboration I A, E.IsEpsilonElaboration g ε →
          ∃ σ : E.Strategy, E.IsBNE σ ∧ tv (E.outcomeMass σ) μ ≤ δ := by
  classical
  rfl

example (g : BaseGame I A) (μ : ActionProfile I A → ℝ) :
    FiniteRobustDistribution g μ ↔
    ((∀ a, 0 ≤ μ a) ∧ (∑ a, μ a) = 1) ∧
      ∀ δ > (0 : ℝ), ∃ b > (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ b →
        ∀ E : Elaboration I A, E.IsFinite → E.IsEpsilonElaboration g ε →
          ∃ σ : E.Strategy, E.IsBNE σ ∧ tv (E.outcomeMass σ) μ ≤ δ := by
  classical
  rfl

example (g : BaseGame I A) (x : ∀ i, DiscreteProb (A i)) :
    RobustMixedProfile g x ↔ RobustDistribution g (fun a => ∏ i, x i (a i)) := Iff.rfl

-- Apply all three results with the game hypotheses and conclusions exposed.
variable (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
  (g : BaseGame I A) (hg : g ∉ exceptionalGames)
include hI hA hg

theorem finite_unique (μ μ' : ActionProfile I A → ℝ)
    (h : FiniteRobustDistribution g μ) (h' : FiniteRobustDistribution g μ') : μ = μ' :=
  KM.Nested.finiteRobustDistributionUniqueStatement_proved hI hA g hg μ μ' h h'

theorem countable_unique (μ μ' : ActionProfile I A → ℝ)
    (h : RobustDistribution g μ) (h' : RobustDistribution g μ') : μ = μ' :=
  KM.Nested.robustDistributionUniqueStatement_proved hI hA g hg μ μ' h h'

theorem mixed_unique (x x' : ∀ i, DiscreteProb (A i))
    (h : RobustMixedProfile g x) (h' : RobustMixedProfile g x') (i : I) (a : A i) :
    x i a = x' i a :=
  KM.Nested.robustMixedProfileUniqueStatement_proved hI hA g hg x x' h h' i a

#print RobustDistribution
#print FiniteRobustDistribution
#print RobustMixedProfile
#print finite_unique
#print countable_unique
#print mixed_unique

end KM.V3.CorollaryAudit
