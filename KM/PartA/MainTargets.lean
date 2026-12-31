import KM.V3.CorollaryTargets

/-!
# Statements for Theorem 1(a) and Corollary 1(a)

Source: the paper, labels `def:normal`, `thm:main`, `def:robust`, `cor:main`.
Games, elaborations, strategies, BNE, outcomes, total variation and the outcome
diameter are the existing definitions of `KM/Model.lean`, `KM/TotalVariation.lean`
and `KM/Corollary.lean`.  Most definitions below copy the shape of an existing one,
which their docstrings name.
-/

noncomputable section

namespace KM

namespace Elaboration

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
variable (E : Elaboration I A)

/-- `max_{a ∈ A} |u_i(a,t) - g_i(a)|`, the integrand of `eq:eta_normality`.
The supremum is over the finite set of action profiles. -/
def payoffDeviation (g : BaseGame I A) (i : I) (t : E.State) : ℝ :=
  ⨆ a : ActionProfile I A, |E.payoff i a t - g i a|

/-- The left-hand side of `eq:eta_normality`: the expectation of `payoffDeviation`
conditional on type `tᵢ`.  Same shape as `interimNumerator` and `interimPayoff`. -/
def expectedDeviation (g : BaseGame I A) (i : I) (tᵢ : E.Types i) : ℝ := by
  classical
  exact (∑' t : E.State, if t i = tᵢ then E.prior t * E.payoffDeviation g i t else 0) /
    E.marginal i tᵢ

/-- `def:normal`, first sentence.  Counterpart of `IsNormal`. -/
def IsEtaNormal (g : BaseGame I A) (η : ℝ) (i : I) (tᵢ : E.Types i) : Prop :=
  E.expectedDeviation g i tᵢ ≤ η

/-- `def:normal`, second sentence.  Counterpart of `IsEpsilonElaboration`, with
`IsEtaNormal` in place of `IsNormal`. -/
def IsEpsilonEtaElaboration (g : BaseGame I A) (ε η : ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ η ∧ 1 - ε ≤ E.prior.eventMass {t | ∀ i, E.IsEtaNormal g η i (t i)}

end Elaboration

end KM

namespace KM.PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- Counterpart of `KM.OutcomeDeterminacy`, with `η` added. -/
def EtaOutcomeDeterminacy (g : BaseGame I A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ →
    ∃ E : Elaboration I A,
      E.IsFinite ∧ E.IsEpsilonEtaElaboration g ε η ∧
      (∃ σ : E.Strategy, E.IsBNE σ) ∧ E.outcomeDiameter < ρ

/-- `thm:main_a`.  Counterpart of `KM.V3.MainTheoremStatement`, without genericity. -/
def MainTheoremAStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
    ∀ g : BaseGame I A, EtaOutcomeDeterminacy g

/-- `def:robust`, first sentence, for elaborations with countable type spaces.
Counterpart of `KM.V3.RobustDistribution`. -/
def StrictlyRobustDistribution (g : BaseGame I A) (μ : ActionProfile I A → ℝ) : Prop := by
  classical
  exact IsProbability μ ∧
    ∀ δ : ℝ, 0 < δ → ∃ εbar : ℝ, 0 < εbar ∧ ∃ ηbar : ℝ, 0 < ηbar ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εbar → ∀ η : ℝ, 0 < η → η ≤ ηbar →
        ∀ E : Elaboration I A, E.IsEpsilonEtaElaboration g ε η →
          ∃ σ : E.Strategy, E.IsBNE σ ∧ tv (E.outcomeMass σ) μ ≤ δ

/-- `def:robust`, first sentence, for elaborations with finite type spaces.
Counterpart of `KM.V3.FiniteRobustDistribution`. -/
def FiniteStrictlyRobustDistribution (g : BaseGame I A)
    (μ : ActionProfile I A → ℝ) : Prop := by
  classical
  exact IsProbability μ ∧
    ∀ δ : ℝ, 0 < δ → ∃ εbar : ℝ, 0 < εbar ∧ ∃ ηbar : ℝ, 0 < ηbar ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εbar → ∀ η : ℝ, 0 < η → η ≤ ηbar →
        ∀ E : Elaboration I A, E.IsFinite → E.IsEpsilonEtaElaboration g ε η →
          ∃ σ : E.Strategy, E.IsBNE σ ∧ tv (E.outcomeMass σ) μ ≤ δ

/-- `cor:main_a`, for elaborations with countable type spaces.
Counterpart of `KM.V3.RobustDistributionUniqueStatement`. -/
def StrictlyRobustUniqueStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
    ∀ g : BaseGame I A, ∀ μ μ' : ActionProfile I A → ℝ,
      StrictlyRobustDistribution g μ → StrictlyRobustDistribution g μ' → μ = μ'

/-- `cor:main_a`, for elaborations with finite type spaces.
Counterpart of `KM.V3.FiniteRobustDistributionUniqueStatement`. -/
def FiniteStrictlyRobustUniqueStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
    ∀ g : BaseGame I A, ∀ μ μ' : ActionProfile I A → ℝ,
      FiniteStrictlyRobustDistribution g μ →
        FiniteStrictlyRobustDistribution g μ' → μ = μ'

end KM.PartA
