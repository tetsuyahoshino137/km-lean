import KM.FiniteComponentMerge

/-! Every equilibrium of the merged game restricts simultaneously to every
component with zero-payoff originals. No equilibrium selection is made. -/
noncomputable section
namespace KM.FiniteComponentMerge
open scoped BigOperators
variable {I K : Type} [Fintype I] [Fintype K]
  {A O : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]
  (E : K → Elaboration I A) [∀ k i, Fintype ((E k).Types i)]
  (original : ∀ k i, O i → (E k).Types i)
  (hinj : ∀ k i, Function.Injective (original k i))
  (q : DiscreteProb K) (hq : ∀ k, 0 < q k)
  (u : I → ActionProfile I A → State E original → ℝ)
local instance mergeEqIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergeEqPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable (σ : (game E original hinj q hq u).Strategy)

theorem payoffAtState_at_helper_atom (k : K) (i : I) (t : (E k).State)
    (ht : t i ∉ Set.range (original k i)) (b : A i) :
    (game E original hinj q hq u).payoffAtState σ i b (embedState E original k t) =
      (E k).payoffAtState (restriction E original hinj q hq u σ k) i b t := by
  unfold Elaboration.payoffAtState
  apply Finset.sum_congr rfl
  intro a _
  rw [payoff_at_helper_atom E original hinj q hq u k i t ht]
  rfl

theorem numerator_atoms (i : I) (ti : Types E original i) (b : A i) :
    (game E original hinj q hq u).expectedPayoffNumerator σ i ti b =
      ∑ k, q k * ∑ t : (E k).State,
        if embedType E original k i (t i) = ti then (E k).prior t *
          (game E original hinj q hq u).payoffAtState σ i b (embedState E original k t)
        else 0 := by
  have he := prior_expectation E original q (fun t => if t i = ti then
    (game E original hinj q hq u).payoffAtState σ i b t else 0)
  simp only [mul_ite, mul_zero] at he
  simpa only [Elaboration.expectedPayoffNumerator, Elaboration.interimNumerator,
    tsum_fintype, game, embedState] using he

/-- Each helper's unnormalized interim vector is multiplied by the same
strictly positive component weight, for every action and every strategy. -/
theorem helper_numerator (k : K) (i : I) (h : Helper E original k i) (b : A i) :
    (game E original hinj q hq u).expectedPayoffNumerator σ i (.inr ⟨k,h⟩) b =
      q k * (E k).expectedPayoffNumerator (restriction E original hinj q hq u σ k)
        i h.val b := by
  rw [numerator_atoms E original hinj q hq u σ]
  rw [Finset.sum_eq_single k]
  · congr 1
    rw [Elaboration.expectedPayoffNumerator, tsum_fintype]
    apply Finset.sum_congr rfl
    intro t _
    simp only [embedType_same_helper_iff E original k i (t i) h]
    by_cases ht : t i = h.val
    · simp only [if_pos ht, Elaboration.interimNumerator]
      rw [payoffAtState_at_helper_atom E original hinj q hq u σ k i t
        (by rw [ht]; exact h.property)]
    · simp only [if_neg ht, Elaboration.interimNumerator]
  · intro l _ hl
    have hz : ∀ t : (E l).State,
        embedType E original l i (t i) ≠ .inr ⟨k,h⟩ := fun t he =>
      hl (embedType_helper_tag E original l k i (t i) h he)
    simp only [if_neg (hz _), Finset.sum_const_zero, mul_zero]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Shared original incentives in the merged game may be completely arbitrary.
Component original types are indifferent because their component payoff is zero. -/
theorem restriction_bne
    (hzero : ∀ k i o, (E k).IsNormal 0 i (original k i o))
    (hσ : (game E original hinj q hq u).IsBNE σ) (k : K) :
    (E k).IsBNE (restriction E original hinj q hq u σ k) := by
  intro i ti b hb c
  apply ((E k).interimPayoff_le_iff_numerator_le _ i ti c b).mpr
  by_cases ht : ti ∈ Set.range (original k i)
  · obtain ⟨o,rfl⟩ := ht
    rw [(E k).normal_zero_numerator i _ (hzero k i o),
      (E k).normal_zero_numerator i _ (hzero k i o)]
  · let h : Helper E original k i := ⟨ti,ht⟩
    have hs : 0 < σ i (.inr ⟨k,h⟩) b := by
      change 0 < σ i (embedType E original k i h.val) b at hb
      rwa [embedType_helper E original k i h] at hb
    have he := ((game E original hinj q hq u).interimPayoff_le_iff_numerator_le σ i
      (.inr ⟨k,h⟩) c b).mp (hσ i (.inr ⟨k,h⟩) b hs c)
    rw [helper_numerator E original hinj q hq u σ k i h c,
      helper_numerator E original hinj q hq u σ k i h b] at he
    exact (mul_le_mul_left (hq k)).mp he

theorem every_bne_restricts_to_all_components
    (hzero : ∀ k i o, (E k).IsNormal 0 i (original k i o)) :
    (game E original hinj q hq u).IsBNE σ →
      ∀ k, (E k).IsBNE (restriction E original hinj q hq u σ k) :=
  fun hσ k => restriction_bne E original hinj q hq u σ hzero hσ k

end KM.FiniteComponentMerge
