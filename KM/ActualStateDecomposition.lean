import KM.OriginalStateDecomposition
import KM.TimeAgentFeedback
import KM.FeedbackImplementationLimit

/-! The retained original law is the actual finite time-agent law, while
the residual measure includes every other state of the elaboration. -/
noncomputable section
namespace KM
open OriginalStateDecomposition
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance actualStateDecidableEq : DecidableEq I := Classical.decEq I
variable {N : ℕ} (hN : 0 < N) (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
  (ι : ∀ i, TimeAgentFeedback.Types I A N → E.Types i)

theorem actual_originalLaw_eq (σ : E.Strategy) :
    originalLaw E ι (NoisePrior.prior N hN) σ =
      TimeAgentFeedback.outcomeLaw hN (FeedbackImplementation.originalRestriction E ι σ) := by
  funext a
  unfold originalLaw actionMeasure TimeAgentFeedback.outcomeLaw
  apply Finset.sum_congr (by ext; simp)
  intro t _
  congr 1

theorem actual_full_outcome_decomposition (hι : ∀ i, Function.Injective (ι i))
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hprior : ∀ t, E.prior (originalState E ι t) = (NoisePrior.prior N hN) t/(1+Λ))
    (σ : E.Strategy) :
    E.outcomeMass σ = addedOutcome
      (TimeAgentFeedback.outcomeLaw hN (FeedbackImplementation.originalRestriction E ι σ))
      (residualOutcome E ι Λ σ) Λ := by
  rw [← actual_originalLaw_eq hN E ι σ]
  exact full_outcome_decomposition E ι hι (NoisePrior.prior N hN) hΛ hprior σ

theorem actual_normality_mass_ge (hι : ∀ i, Function.Injective (ι i))
    {Λ L ν s : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hν : 0 ≤ ν) (hs : 0 < s)
    (hprior : ∀ t, E.prior (originalState E ι t) = (NoisePrior.prior N hN) t/(1+Λ))
    (g : BaseGame I A)
    (hnormal : ∀ i t, t ∈ GoodTypes.goodSet L ν s → E.IsNormal g i (ι i t)) :
    1-badTypeBound (Fintype.card I) L ν (Fintype.card (TimeAgentFeedback.Coordinate I A)) s-Λ ≤
      E.prior.eventMass {t | ∀ i, E.IsNormal g i (t i)} := by
  have heps := badTypeBound_nonneg (n := Fintype.card I)
    (d := (Fintype.card (TimeAgentFeedback.Coordinate I A) : ℝ)) hL hν hs
  have hgood := GoodTypes.allGood_mass_ge (I := I)
    (D := TimeAgentFeedback.Coordinate I A) hN L ν s hL hν hs
  calc
    _ ≤ (1-badTypeBound (Fintype.card I) L ν
        (Fintype.card (TimeAgentFeedback.Coordinate I A)) s)/(1+Λ) :=
      RealizationMassAccounting.normal_mass_normalization heps hΛ
    _ ≤ (NoisePrior.prior (I := I) (D := TimeAgentFeedback.Coordinate I A) N hN).eventMass
        (GoodTypes.allGood L ν s)/(1+Λ) :=
      div_le_div_of_nonneg_right hgood (by linarith)
    _ ≤ _ := normality_mass_ge E ι hι (NoisePrior.prior N hN) hΛ hprior g
      (fun _ => GoodTypes.goodSet L ν s) hnormal

#print axioms actual_full_outcome_decomposition
#print axioms actual_normality_mass_ge
end KM
