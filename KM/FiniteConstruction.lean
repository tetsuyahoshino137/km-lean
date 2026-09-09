import KM.Completion
import KM.Corollary

/-!
# Conditional fixed-N completion in the actual elaboration model

This file does not postulate the main theorem. It proves a conditional
intermediate theorem whose hypotheses explicitly enumerate the missing
analytic, realization, equilibrium-existence and normality inputs.
The conclusion uses the actual `Elaboration.outcomeMass`, exact normality,
all typewise BNE, and the actual `Elaboration.outcomeDiameter` from the model.

Source: `260908main5.tex`, lines 782–852 (and 947–960).
-/

noncomputable section

namespace KM

open Filter Topology

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

local instance finiteConstructionDecidableEq : DecidableEq I := Classical.decEq I

namespace Elaboration

/-- Derive the full action-law decomposition in the actual model from a
partition of all states and the normalized prior weights. The state kernels
are the actual players' independent mixed actions, not assumed outcome laws. -/
theorem outcomeMass_decomposition_of_state_partition (E : Elaboration I A)
    {S T : Type} [Fintype S] [Fintype T] (e : S ⊕ T ≃ E.State)
    (w : S → ℝ) (v : T → ℝ) (Λ : ℝ)
    (hprior : ∀ z, E.prior (e z) = Sum.elim w v z / (1 + Λ))
    (σ : E.Strategy) :
    E.outcomeMass σ = addedOutcome
      (actionMeasure w (fun s a => ∏ i, σ i ((e (.inl s)) i) (a i)))
      (actionMeasure v (fun t a => ∏ i, σ i ((e (.inr t)) i) (a i))) Λ := by
  calc
    E.outcomeMass σ = actionMeasure (fun z : S ⊕ T => Sum.elim w v z / (1 + Λ))
        (Sum.elim (fun s a => ∏ i, σ i ((e (.inl s)) i) (a i))
          (fun t a => ∏ i, σ i ((e (.inr t)) i) (a i))) := by
      funext a
      unfold outcomeMass
      rw [← e.tsum_eq (fun t => E.prior t * ∏ i, σ i (t i) (a i)), tsum_fintype]
      unfold actionMeasure
      apply Finset.sum_congr rfl
      intro z _
      rw [hprior]
      cases z <;> rfl
    _ = _ := full_action_decomposition _ _ _ _ _

/-- The actual model's complete action law obeys the added-state TV bound,
including Λ=0, once its prior has the original/added state normalization.
This proves the probabilistic step; it does not construct that prior. -/
theorem outcomeMass_tv_le_of_state_partition (E : Elaboration I A)
    {S T : Type} [Fintype S] [Fintype T] (e : S ⊕ T ≃ E.State)
    {w : S → ℝ} {v : T → ℝ} {Λ : ℝ}
    (hw : IsProbability w) (hv : ∀ t, 0 ≤ v t) (hmass : (∑ t, v t) = Λ)
    (hprior : ∀ z, E.prior (e z) = Sum.elim w v z / (1 + Λ))
    (σ : E.Strategy) :
    tv (E.outcomeMass σ)
      (actionMeasure w (fun s a => ∏ i, σ i ((e (.inl s)) i) (a i))) ≤ Λ / (1 + Λ) := by
  have hk (z : S ⊕ T) : IsProbability
      (fun a : ActionProfile I A => ∏ i, σ i ((e z) i) (a i)) := by
    let p := independentAction I A (fun i => σ i ((e z) i))
    exact ⟨p.nonneg, p.finite_total⟩
  rw [E.outcomeMass_decomposition_of_state_partition e w v Λ hprior σ]
  apply addedOutcome_tv_le (actionMeasure_isProbability hw (fun s => hk (.inl s)))
    (actionMeasure_nonneg hv (fun t => hk (.inr t)))
    ((actionMeasure_mass v (fun t => hk (.inr t))).trans hmass)
  rw [← hmass]
  exact Finset.sum_nonneg fun t _ => hv t

end Elaboration

/-- Exactly all BNE restrictions, not an arbitrarily selected equilibrium. -/
def bneRestrictions {X : Type*} (E : ℕ → Elaboration I A)
    (restrict : ∀ l, (E l).Strategy → X) (l : ℕ) : Set X :=
  {x | ∃ σ : (E l).Strategy, (E l).IsBNE σ ∧ restrict l σ = x}

theorem bneRestrictions_nonempty {X : Type*} (E : ℕ → Elaboration I A)
    (restrict : ∀ l, (E l).Strategy → X)
    (hne : ∀ l, ∃ σ : (E l).Strategy, (E l).IsBNE σ) (l : ℕ) :
    (bneRestrictions E restrict l).Nonempty := by
  obtain ⟨σ, hσ⟩ := hne l
  exact ⟨restrict l σ, σ, hσ, rfl⟩

/-- Recover one actual BNE at every index from a full selection of BNE
restrictions. Thus the topological input follows from proposition (c) stated
for full equilibrium sequences, even though elaboration type sets vary with l. -/
theorem selectionLimitProperty_of_bne_sequence_limits
    {X : Type*} [TopologicalSpace X] (E : ℕ → Elaboration I A)
    (restrict : ∀ l, (E l).Strategy → X) (F : Set X)
    (hlimit : ∀ (σ : ∀ l, (E l).Strategy), (∀ l, (E l).IsBNE (σ l)) →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ x,
        Tendsto (fun n => restrict (φ n) (σ (φ n))) atTop (𝓝 x) → x ∈ F) :
    SelectionLimitProperty (bneRestrictions E restrict) F := by
  intro v hv φ hφ x htendsto
  choose σ hσ heq using hv
  apply hlimit σ hσ φ hφ x
  simpa only [heq] using htendsto

/-- A fully proved conditional completion for one fixed original strategy
space (one fixed N). Every unproved construction input is an explicit argument.

In particular `hlimit` is realization (c); `hfeedback` is the analytic feedback
outcome estimate; `hfinite`, `hne`, `hnormal`, `haddedBound`, and `hdecomposition`
are realization/existence obligations, not facts established by this theorem.
-/
theorem finite_construction_conditional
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
    (hne : ∀ l, ∃ σ : (E l).Strategy, (E l).IsBNE σ)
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
  have huniform := fixed_level_uniform_tv (bneRestrictions E restrict) F
    (bneRestrictions_nonempty E restrict hne) hlimit original hcontinuous center hρ hfeedback
  obtain ⟨l, hlrestriction, hlτ⟩ := exists_implementation_index huniform hτ hε hρ
  have hτε : τ l < ε / 4 := (lt_min_iff.mp hlτ).1
  have hτρ : τ l < ρ / 16 := (lt_min_iff.mp hlτ).2
  have hbudget : K * εstar + Dκ + τ l < ε := by linarith
  have hmassBound : Λ l < 3 * ρ / 16 := by nlinarith [haddedBound l]
  obtain ⟨σ₀, hσ₀⟩ := hne l
  have hΛnonneg : 0 ≤ Λ l := by
    rw [← hχmass l σ₀ hσ₀]
    exact Finset.sum_nonneg fun a _ => hχnonneg l σ₀ hσ₀ a
  have helab : (E l).IsEpsilonElaboration g ε := by
    refine ⟨hε.le, ?_⟩
    linarith [hnormal l]
  have hradius (σ : (E l).Strategy) (hσ : (E l).IsBNE σ) :
      tv ((E l).outcomeMass σ) center < 7 * ρ / 16 := by
    rw [hdecomposition l σ hσ]
    apply full_outcome_radius (hprobability (restrict l σ)) (hχnonneg l σ hσ)
      (hχmass l σ hσ) hΛnonneg hmassBound
    exact hlrestriction (restrict l σ) ⟨σ, hσ, rfl⟩
  have hdiameter : (E l).outcomeDiameter ≤ 7 * ρ / 8 := by
    apply csSup_le ((E l).outcomeDistances_nonempty ⟨σ₀, hσ₀⟩)
    rintro d ⟨σ, σ', hσ, hσ', rfl⟩
    have htri := tv_triangle ((E l).outcomeMass σ) center ((E l).outcomeMass σ')
    rw [tv_symm center ((E l).outcomeMass σ')] at htri
    linarith [hradius σ hσ, hradius σ' hσ']
  exact ⟨l, hfinite l, helab, ⟨σ₀, hσ₀⟩, hdiameter, by linarith⟩

end KM
