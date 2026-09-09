import KM.FeedbackImplementationLimit
import KM.TimeAgentFeedback

/-! Actual time-agent instance of the all-BNE subsequential limit bridge.
This theorem discharges the limiting support argument; constructing the
uniform numerator approximation and exact ranking is still required. -/
noncomputable section
namespace KM
open Filter Topology
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]

theorem actual_time_agent_limits_of_uniform_numerators {N : ℕ}
    (V : TimeAgentFeedback.StateSpace I A → TimeAgentFeedback.StateSpace I A)
    (ν η : ℝ) (E : ℕ → Elaboration I A)
    (ι : ∀ l i, TimeAgentFeedback.Types I A N → (E l).Types i)
    (scale err : ℕ → ℝ) (hscale : ∀ l, 0 < scale l)
    (H : TimeAgentFeedback.Strategy I A N → ∀ c : TimeAgentFeedback.Agent I A N, A c.1 → ℝ)
    (hH : ∀ c a, Continuous (fun x => H x c a))
    (herr : Tendsto err atTop (𝓝 0))
    (happrox : ∀ l σ, (E l).IsBNE σ → ∀ c a,
      |scale l*(E l).expectedPayoffNumerator σ c.1 (ι l c.1 c.2) a-
        H (FeedbackImplementation.originalRestriction (E l) (ι l) σ) c a| ≤ err l)
    (hmax : ∀ x c a, (∀ b, H x c b ≤ H x c a) ↔
      (∀ b, TimeAgentFeedback.feedback V ν η x c b ≤ TimeAgentFeedback.feedback V ν η x c a)) :
    ∀ (σ : ∀ l, (E l).Strategy), (∀ l, (E l).IsBNE (σ l)) →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ x,
        Tendsto (fun n => FeedbackImplementation.originalRestriction (E (φ n)) (ι (φ n)) (σ (φ n)))
          atTop (𝓝 x) → TimeAgentFeedback.IsFeedbackEquilibrium V ν η x := by
  classical
  intro σ hσ φ hφ x hx
  exact FeedbackImplementation.every_bne_subsequence_limit E ι scale err hscale H
    (TimeAgentFeedback.feedback V ν η) hH herr happrox hmax σ hσ φ hφ x hx

#print axioms actual_time_agent_limits_of_uniform_numerators
end KM
