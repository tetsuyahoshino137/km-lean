import KM.ActualStateDecomposition
import KM.ActualImplementationLimit
import KM.ActualCompletion

/-! A conditional fixed-N completion with concrete retained-prior and
numerator inputs. The full outcome measure, normality loss, BNE existence,
all-subsequence limit argument, compactness, and strict supremum bound are
proved here. Constructing the input games and their uniform numerator
estimate is still required; this is not the general main theorem. -/
noncomputable section
namespace KM
open Filter Topology OriginalStateDecomposition
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance numeratorCompletionDecidableEq : DecidableEq I := Classical.decEq I

theorem actual_time_agent_completion_from_uniform_numerators
    {N : ℕ} (hN : 0 < N)
    (V : TimeAgentFeedback.StateSpace I A → TimeAgentFeedback.StateSpace I A)
    (ν η L s : ℝ) (hL : 0 ≤ L) (hν : 0 ≤ ν) (hs : 0 < s)
    (g : BaseGame I A) (E : ℕ → Elaboration I A)
    [∀ l i, Fintype ((E l).Types i)]
    (ι : ∀ l i, TimeAgentFeedback.Types I A N → (E l).Types i)
    (hι : ∀ l i, Function.Injective (ι l i))
    (center : ActionProfile I A → ℝ) (Λ τ err : ℕ → ℝ)
    (H : TimeAgentFeedback.Strategy I A N → ∀ c : TimeAgentFeedback.Agent I A N, A c.1 → ℝ)
    (hH : ∀ c a, Continuous (fun x => H x c a))
    (hmax : ∀ x c a, (∀ b, H x c b ≤ H x c a) ↔
      (∀ b, TimeAgentFeedback.feedback V ν η x c b ≤ TimeAgentFeedback.feedback V ν η x c a))
    (hΛ : ∀ l, 0 ≤ Λ l) (hτ : Tendsto τ atTop (𝓝 0))
    (herr : Tendsto err atTop (𝓝 0))
    (hprior : ∀ l t, (E l).prior (originalState (E l) (ι l) t) =
      (NoisePrior.prior N hN) t/(1+Λ l))
    (hnormal : ∀ l i t, t ∈ GoodTypes.goodSet L ν s → (E l).IsNormal g i (ι l i t))
    (happrox : ∀ l σ, (E l).IsBNE σ → ∀ c a,
      |(1+Λ l)*(E l).expectedPayoffNumerator σ c.1 (ι l c.1 c.2) a-
        H (FeedbackImplementation.originalRestriction (E l) (ι l) σ) c a| ≤ err l)
    {ε ρ K εstar Dκ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hstar : εstar = badTypeBound (Fintype.card I) L ν
      (Fintype.card (TimeAgentFeedback.Coordinate I A)) s)
    (hKε : K*εstar < ε/4) (hDε : Dκ < ε/4)
    (hKρ : K*εstar < ρ/16) (hDρ : Dκ < ρ/16)
    (hadded : ∀ l, Λ l ≤ Dκ+(K-1)*εstar+τ l)
    (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (hfeedback : ∀ x : TimeAgentFeedback.Strategy I A N,
      TimeAgentFeedback.IsFeedbackEquilibrium V ν η x →
        tv (TimeAgentFeedback.outcomeLaw hN x) center < ρ/8) :
    ∃ l, (E l).IsFinite ∧ (E l).IsEpsilonElaboration g ε ∧
      (∃ σ : (E l).Strategy, (E l).IsBNE σ) ∧
      (E l).outcomeDiameter ≤ 7*ρ/8 ∧ (E l).outcomeDiameter < ρ := by
  let restrict := fun l σ => FeedbackImplementation.originalRestriction (E l) (ι l) σ
  have hstar0 : 0 ≤ εstar := by
    rw [hstar]
    exact badTypeBound_nonneg hL hν hs
  have hscale : ∀ l, 0 < 1+Λ l := fun l => by linarith [hΛ l]
  have hlimit := actual_time_agent_limits_of_uniform_numerators V ν η E ι
    (fun l => 1+Λ l) err hscale H hH herr happrox hmax
  have hnormalMass : ∀ l, 1-(K*εstar+Dκ+τ l) ≤
      (E l).prior.eventMass {t | ∀ i, (E l).IsNormal g i (t i)} := by
    intro l
    have hn := actual_normality_mass_ge hN (E l) (ι l) (hι l) (hΛ l)
      hL hν hs (hprior l) g (hnormal l)
    rw [← hstar] at hn
    have ha := hadded l
    have hnum : 1-(K*εstar+Dκ+τ l) ≤ 1-εstar-Λ l := by linarith
    exact hnum.trans hn
  exact actual_time_agent_completion hN V ν η g E restrict center
    (fun l => residualOutcome (E l) (ι l) (Λ l)) Λ τ
    hε hρ hstar0 hKε hDε hKρ hDρ hτ (fun l i => inferInstance) hA hlimit hfeedback
    hnormalMass hadded
    (fun l σ _ => residualOutcome_nonneg (E l) (ι l) (hΛ l) σ)
    (fun l σ _ => residualOutcome_mass (E l) (ι l) (hι l) (NoisePrior.prior N hN)
      (hΛ l) (hprior l) σ)
    (fun l σ _ => actual_full_outcome_decomposition hN (E l) (ι l) (hι l)
      (hΛ l) (hprior l) σ)

#print axioms actual_time_agent_completion_from_uniform_numerators
end KM
