import KM.Nested.MomentTargets
import KM.Nested.ComparisonTargets
import KM.Nested.PriorTargets
import KM.Nested.ForecastTargets

/-! Uniform bounds and parameter order for the concrete game. -/
noncomputable section
open Classical
namespace KM.Nested
variable {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]

def listBound (N J : ℕ) : ℝ := Fintype.card I * (2:ℝ)^(N-1) * err A J N

def bound (b : ℝ) (N J : ℕ) : ℝ := (listBound A N J + R A b N J) / (1 + R A b N J)

def MassBoundStatement : Prop :=
  ∀ N J : ℕ, 0 < J → ∀ b : ℝ, 0 < b →
    R A b N J = (∑ _i : I, ∑ w : Word A N J,
      if Regular b w then z A N J * Lambda b w else 0) ∧ R A b N J ≤ 2 * risk A b

def NormalBoundStatement : Prop :=
  ∀ N J : ℕ, 0 < N → 0 < J → ∀ b : ℝ, 0 < b → Concentrated I b N →
  ∀ (g : BaseGame I A) (E : Experiment g b N J),
    1 - E.game.prior.eventMass {t | ∀ i, E.game.IsNormal g i (t i)} ≤
      (risk A b + R A b N J) / (1 + R A b N J) ∧
    (risk A b + R A b N J) / (1 + R A b N J) ≤ 3 * risk A b

def ListTVStatement : Prop :=
  2 ≤ Fintype.card I →
  ∀ g : BaseGame I A, g ∉ V3.exceptionalGames →
  ∀ N J : ℕ, 0 < N → 0 < J → ∀ (b : ℝ) (σ τ : Policy A N J),
    Optimal g b σ → Optimal g b τ → tv (nu σ) (nu τ) ≤ listBound A N J

def OutcomeSplitStatement : Prop :=
  ∀ N J : ℕ, 0 < N → 0 < J → ∀ (g : BaseGame I A) (b : ℝ) (E : Experiment g b N J)
    (σ : E.game.Strategy), ∃ χ : ActionProfile I A → ℝ, (∀ a, 0 ≤ χ a) ∧
      (∑ a, χ a) = R A b N J ∧
      E.game.outcomeMass σ = addedOutcome (nu (E.lists σ)) χ (R A b N J)

def OutcomeTVStatement : Prop :=
  2 ≤ Fintype.card I →
  ∀ g : BaseGame I A, g ∉ V3.exceptionalGames →
  ∀ N J : ℕ, 0 < N → 0 < J → ∀ (b : ℝ) (E : Experiment g b N J)
    (σ τ : E.game.Strategy), E.game.IsBNE σ → E.game.IsBNE τ →
      tv (E.game.outcomeMass σ) (E.game.outcomeMass τ) ≤ bound A b N J

def ParametersStatement : Prop :=
  ∀ ε ρ : ℝ, 0 < ε → 0 < ρ →
    ∃ b : ℝ, 0 < b ∧ 3 * risk A b < min ε (ρ/2) ∧
    ∃ N : ℕ, 0 < N ∧ Concentrated I b N ∧
    ∃ J : ℕ, 0 < J ∧ listBound A N J < ρ/2

def DiameterStatement : Prop :=
  2 ≤ Fintype.card I →
  ∀ g : BaseGame I A, g ∉ V3.exceptionalGames →
  ∀ N J : ℕ, 0 < N → 0 < J → ∀ b ρ : ℝ, 0 < b → 0 < ρ →
    3 * risk A b < ρ/2 → listBound A N J < ρ/2 →
    ∀ E : Experiment g b N J, (∃ σ : E.game.Strategy, E.game.IsBNE σ) →
      E.game.outcomeDiameter ≤ bound A b N J ∧ bound A b N J < ρ

end KM.Nested
