import KM.FiniteComponentMergeEquilibrium

/-! Exact probability identities for the merged finite game. -/
noncomputable section
namespace KM.FiniteComponentMerge
open scoped BigOperators
variable {I K : Type} [Fintype I] [Fintype K]
  {A O : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]
  (E : K → Elaboration I A) [∀ k i, Fintype ((E k).Types i)]
  (original : ∀ k i, O i → (E k).Types i)
  (hinj : ∀ k i, Function.Injective (original k i))
  (q : DiscreteProb K)
local instance mergeLawsIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergeLawsPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def originalState (o : ∀ i, O i) : State E original := fun i => .inl (o i)
def componentOriginalState (k : K) (o : ∀ i, O i) : (E k).State :=
  fun i => original k i (o i)

include hinj in
theorem embedState_original (k : K) (o : ∀ i, O i) :
    embedState E original k (componentOriginalState E original k o) =
      originalState E original o := by
  funext i
  exact embedType_original E original hinj k i (o i)

theorem embedState_eq_helper_atom_tag (l k : K) (s : (E l).State)
    (t : (E k).State) (i : I) (ht : t i ∉ Set.range (original k i))
    (he : embedState E original l s = embedState E original k t) : l = k := by
  have hc := congrFun he i
  change embedType E original l i (s i) = embedType E original k i (t i) at hc
  rw [show embedType E original k i (t i) = .inr ⟨k,⟨t i,ht⟩⟩ from
    embedType_helper E original k i ⟨t i,ht⟩] at hc
  exact embedType_helper_tag E original l k i (s i) ⟨t i,ht⟩ hc

/-- A state containing any private helper can come only from that component. -/
theorem prior_at_helper_atom (k : K) (t : (E k).State) (i : I)
    (ht : t i ∉ Set.range (original k i)) :
    prior E original q (embedState E original k t) = q k * (E k).prior t := by
  classical
  simp only [prior, NoisePrior.pushforward, NoisePrior.ofFinite, NoisePrior.pushMass, atomPrior]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp only [observe, (embedState_injective E original k).eq_iff]
    simp
  · intro l _ hl
    have he : ∀ s : (E l).State, embedState E original l s ≠ embedState E original k t :=
      fun s h => hl (embedState_eq_helper_atom_tag E original l k s t i ht h)
    simp only [observe, if_neg (he _), Finset.sum_const_zero]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

include hinj in
/-- All-original collisions add the probabilities of every component. -/
theorem prior_at_original_state (o : ∀ i, O i) :
    prior E original q (originalState E original o) =
      ∑ k, q k * (E k).prior (componentOriginalState E original k o) := by
  classical
  simp only [prior, NoisePrior.pushforward, NoisePrior.ofFinite, NoisePrior.pushMass, atomPrior]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  simp only [observe, ← embedState_original E original hinj k o,
    (embedState_injective E original k).eq_iff]
  simp

theorem prior_eventMass (S : Set (State E original)) :
    (prior E original q).eventMass S =
      ∑ k, q k * (E k).prior.eventMass ((embedState E original k) ⁻¹' S) := by
  have he := prior_expectation E original q (fun t => if t ∈ S then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, DiscreteProb.eventMass,
    tsum_fintype, Set.mem_preimage] using he

variable (hq : ∀ k, 0 < q k)
  (u : I → ActionProfile I A → State E original → ℝ)
  (σ : (game E original hinj q hq u).Strategy)

/-- Full action distributions include every component's original and added states. -/
theorem outcome_mixture (a : ActionProfile I A) :
    (game E original hinj q hq u).outcomeMass σ a =
      ∑ k, q k * (E k).outcomeMass (restriction E original hinj q hq u σ k) a := by
  have he := prior_expectation E original q (fun t => ∏ i, σ i (t i) (a i))
  simpa only [Elaboration.outcomeMass, tsum_fintype, game, restriction, embedState] using he

theorem helper_marginal (k : K) (i : I) (h : Helper E original k i) :
    (game E original hinj q hq u).marginal i (.inr ⟨k,h⟩) =
      q k * (E k).marginal i h.val := by
  classical
  change (prior E original q).eventMass {t | t i = .inr ⟨k,h⟩} = _
  rw [prior_eventMass E original q, Finset.sum_eq_single k]
  · congr 1
    simp only [DiscreteProb.eventMass, Set.mem_preimage, Set.mem_setOf_eq, embedState]
    simp only [embedType_same_helper_iff E original k i _ h]
    rfl
  · intro l _ hl
    have hz : ∀ t : (E l).State, embedType E original l i (t i) ≠ .inr ⟨k,h⟩ :=
      fun t he => hl (embedType_helper_tag E original l k i (t i) h he)
    simp only [DiscreteProb.eventMass, Set.mem_preimage, Set.mem_setOf_eq, embedState,
      if_neg (hz _), tsum_zero, mul_zero]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- The normalization cancels: helper conditional pure-action payoffs agree exactly. -/
theorem helper_interimPayoff (k : K) (i : I) (h : Helper E original k i) (b : A i) :
    (game E original hinj q hq u).interimPayoff σ i (.inr ⟨k,h⟩) b =
      (E k).interimPayoff (restriction E original hinj q hq u σ k) i h.val b := by
  change (game E original hinj q hq u).expectedPayoffNumerator σ i (.inr ⟨k,h⟩) b /
    (game E original hinj q hq u).marginal i (.inr ⟨k,h⟩) = _
  rw [helper_numerator E original hinj q hq u σ,
    helper_marginal E original hinj q hq u]
  exact mul_div_mul_left _ _ (hq k).ne'

end KM.FiniteComponentMerge
