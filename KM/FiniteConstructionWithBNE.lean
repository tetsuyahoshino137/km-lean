import KM.FiniteConstruction
import KM.FiniteBNE

/-! Fixed-N completion with the finite BNE existence obligation discharged.
The original conditional declaration remains available for its audit trail.
The analytic and realization hypotheses below remain explicit open inputs. -/

noncomputable section
namespace KM
open Filter Topology

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
local instance finiteConstructionWithBNEDecidableEq : DecidableEq I := Classical.decEq I

theorem finite_construction_with_bne
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
    (g : BaseGame I A) (E : ℕ → Elaboration I A)
    (restrict : ∀ l, (E l).Strategy → X) (F : Set X)
    (original : X → ActionProfile I A → ℝ) (center : ActionProfile I A → ℝ)
    (χ : ∀ l, (E l).Strategy → ActionProfile I A → ℝ) (Λ τ : ℕ → ℝ)
    {ε ρ K εstar Dκ : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hstar : 0 ≤ εstar)
    (hKε : K * εstar < ε / 4) (hDε : Dκ < ε / 4)
    (hKρ : K * εstar < ρ / 16) (hDρ : Dκ < ρ / 16)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hfinite : ∀ l, (E l).IsFinite)
    (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (hlimit : SelectionLimitProperty (bneRestrictions E restrict) F)
    (hcontinuous : Continuous original)
    (hprobability : ∀ x, IsProbability (original x))
    (hfeedback : ∀ x ∈ F, tv (original x) center < ρ / 8)
    (hnormal : ∀ l, 1 - (K * εstar + Dκ + τ l) ≤
      (E l).prior.eventMass {t | ∀ i, (E l).IsNormal g i (t i)})
    (haddedBound : ∀ l, Λ l ≤ Dκ + (K - 1) * εstar + τ l)
    (hχnonneg : ∀ l σ, (E l).IsBNE σ → ∀ a, 0 ≤ χ l σ a)
    (hχmass : ∀ l σ, (E l).IsBNE σ → (∑ a, χ l σ a) = Λ l)
    (hdecomposition : ∀ l σ, (E l).IsBNE σ →
      (E l).outcomeMass σ = addedOutcome (original (restrict l σ)) (χ l σ) (Λ l)) :
    ∃ l, (E l).IsFinite ∧ (E l).IsEpsilonElaboration g ε ∧
      (∃ σ : (E l).Strategy, (E l).IsBNE σ) ∧
      (E l).outcomeDiameter ≤ 7 * ρ / 8 ∧ (E l).outcomeDiameter < ρ := by
  exact finite_construction_conditional g E restrict F original center χ Λ τ
    hε hρ hstar hKε hDε hKρ hDρ hτ hfinite
    (fun l => (E l).bne_exists_of_paper_actions (hfinite l) hA)
    hlimit hcontinuous hprobability hfeedback hnormal haddedBound
    hχnonneg hχmass hdecomposition

#print axioms finite_construction_with_bne
end KM
