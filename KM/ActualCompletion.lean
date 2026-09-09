import KM.TimeAgentFeedback
import KM.FiniteConstructionWithBNE

/-! Fixed-N completion for the actual prefix time-agent problem.
The original-law continuity and probability, and finite BNE existence, are
now discharged. The remaining realization and analytic inputs are explicit.
This is still a conditional intermediate theorem, not the main theorem. -/
noncomputable section
namespace KM
open Filter Topology
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
local instance actualCompletionDecidableEq : DecidableEq I := Classical.decEq I

theorem actual_time_agent_completion
    {N : ℕ} (hN : 0 < N)
    (V : TimeAgentFeedback.StateSpace I A → TimeAgentFeedback.StateSpace I A)
    (ν η : ℝ) (g : BaseGame I A) (E : ℕ → Elaboration I A)
    (restrict : ∀ l, (E l).Strategy → TimeAgentFeedback.Strategy I A N)
    (center : ActionProfile I A → ℝ)
    (χ : ∀ l, (E l).Strategy → ActionProfile I A → ℝ) (Λ τ : ℕ → ℝ)
    {ε ρ K εstar Dκ : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hstar : 0 ≤ εstar)
    (hKε : K * εstar < ε / 4) (hDε : Dκ < ε / 4)
    (hKρ : K * εstar < ρ / 16) (hDρ : Dκ < ρ / 16)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hfinite : ∀ l, (E l).IsFinite)
    (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (hlimit : ∀ (σ : ∀ l, (E l).Strategy), (∀ l, (E l).IsBNE (σ l)) →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ x,
        Tendsto (fun n => restrict (φ n) (σ (φ n))) atTop (𝓝 x) →
          TimeAgentFeedback.IsFeedbackEquilibrium V ν η x)
    (hfeedback : ∀ x : TimeAgentFeedback.Strategy I A N,
      TimeAgentFeedback.IsFeedbackEquilibrium V ν η x →
        tv (TimeAgentFeedback.outcomeLaw hN x) center < ρ / 8)
    (hnormal : ∀ l, 1 - (K * εstar + Dκ + τ l) ≤
      (E l).prior.eventMass {t | ∀ i, (E l).IsNormal g i (t i)})
    (haddedBound : ∀ l, Λ l ≤ Dκ + (K - 1) * εstar + τ l)
    (hχnonneg : ∀ l σ, (E l).IsBNE σ → ∀ a, 0 ≤ χ l σ a)
    (hχmass : ∀ l σ, (E l).IsBNE σ → (∑ a, χ l σ a) = Λ l)
    (hdecomposition : ∀ l σ, (E l).IsBNE σ →
      (E l).outcomeMass σ = addedOutcome
        (TimeAgentFeedback.outcomeLaw hN (restrict l σ)) (χ l σ) (Λ l)) :
    ∃ l, (E l).IsFinite ∧ (E l).IsEpsilonElaboration g ε ∧
      (∃ σ : (E l).Strategy, (E l).IsBNE σ) ∧
      (E l).outcomeDiameter ≤ 7 * ρ / 8 ∧ (E l).outcomeDiameter < ρ := by
  letI : ∀ i, Nonempty (A i) := fun i => Fintype.card_pos_iff.mp (by linarith [hA i])
  letI : CompactSpace (TimeAgentFeedback.Strategy I A N) :=
    isCompact_iff_compactSpace.mp (FeedbackExistence.strategySet_compact
      (A := fun c : TimeAgentFeedback.Agent I A N => A c.1))
  exact finite_construction_with_bne g E restrict
    {x | TimeAgentFeedback.IsFeedbackEquilibrium V ν η x}
    (TimeAgentFeedback.outcomeLaw hN) center χ Λ τ
    hε hρ hstar hKε hDε hKρ hDρ hτ hfinite hA
    (selectionLimitProperty_of_bne_sequence_limits E restrict _ hlimit)
    (TimeAgentFeedback.outcomeLaw_continuous hN)
    (TimeAgentFeedback.outcomeLaw_probability hN)
    hfeedback hnormal haddedBound hχnonneg hχmass hdecomposition

#print axioms actual_time_agent_completion
end KM
