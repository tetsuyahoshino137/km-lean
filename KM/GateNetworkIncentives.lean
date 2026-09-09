import KM.GateNetwork

/-! Complete, atomwise incentive calculations for the actual finite network. -/
noncomputable section
namespace KM.GateNetwork
open scoped BigOperators
local instance networkIncentivePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance networkIncentiveBoolDecidableEq : DecidableEq Bool := Classical.decEq Bool
variable {S T A B : Type} {M : ℕ}
  [Fintype S] [Fintype T] [Fintype A] [Fintype B]
variable (p : DiscreteProb (S × T)) (recipient : S) (last : Fin M)
  (hS : ∀ s, ∃ t, 0 < p (s,t)) (hT : ∀ t, ∃ s, 0 < p (s,t))
  (g : BaseGame Bool (Actions A B)) (N : Specification T B M)
  (Rhigh Rlow : A) (Chigh Clow : B) (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

def atomExpectation (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy) (i : Bool) (a : Actions A B i) (ω : Atom S T M) : ℝ :=
  ∑ v : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).OpponentAction i, (∏ j : {j : Bool // j ≠ i}, σ j (observe recipient last ω j) (v j)) *
    atomPayoff g N Rhigh Rlow Chigh Clow r i ((game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).insertAction i a v) ω

private theorem opponent_constant (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy) (i : Bool) (ω : Atom S T M) (z : ℝ) :
    (∑ v : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).OpponentAction i,
      (∏ j : {j : Bool // j ≠ i}, σ j (observe recipient last ω j) (v j)) * z) = z := by
  rw [← Finset.sum_mul]
  have ht := (independentAction {j : Bool // j ≠ i} (fun j => Actions A B j)
    (fun j => σ j (observe recipient last ω j))).finite_total
  change (∑ v : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).OpponentAction i,
    ∏ j : {j : Bool // j ≠ i}, σ j (observe recipient last ω j) (v j)) = 1 at ht
  rw [ht, one_mul]

theorem expectation_read (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy) (n : Fin M) (t : T) (a : A) :
    atomExpectation p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ false a (readAtom n t) =
      if a = Rhigh then (∑ b, N.input n t b * σ true (.inl t) b)/r
      else if a = Rlow then 0 else -1 := by
  classical
  unfold atomExpectation
  by_cases hh : a = Rhigh
  · subst a
    simp only [readAtom, atomPayoff, Elaboration.insertAction, GateExtension.helperPayoff,
      ↓reduceDIte, Bool.true_eq_false, ↓reduceIte]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    have h := independentAction_expectation_coordinate
      (fun k : {k : Bool // k ≠ false} => σ k (observe recipient last (readAtom n t) k))
      ⟨true, by simp⟩ (N.input n t)
    simpa only [readAtom, observe, mul_comm] using h
  · by_cases hl : a = Rlow
    · subst a
      simp [readAtom, atomPayoff, Elaboration.insertAction, GateExtension.helperPayoff, hh]
    · simp only [readAtom, atomPayoff, Elaboration.insertAction, GateExtension.helperPayoff,
        hh, hl, ↓reduceDIte, Bool.true_eq_false, ↓reduceIte]
      exact opponent_constant p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv
        σ false (readAtom n t) (-1)

theorem expectation_controller_pair (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy) (n j : Fin M) (a : A) :
    atomExpectation p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ false a (pairAtom n j) =
      if a = Rhigh then
        (if n = j then N.bias n - σ true (.inr j) Chigh
          else N.wire n j * σ true (.inr j) Chigh)/r
      else if a = Rlow then 0 else -1 := by
  classical
  unfold atomExpectation
  by_cases hh : a = Rhigh
  · subst a
    simp only [pairAtom, atomPayoff, Elaboration.insertAction, GateExtension.helperPayoff,
      ↓reduceDIte, Bool.true_eq_false, ↓reduceIte]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    by_cases hnj : n = j
    · subst j
      simp only [↓reduceIte]
      have h := independentAction_expectation_affine_indicator
        (fun k : {k : Bool // k ≠ false} => σ k (observe recipient last (pairAtom n n) k))
        ⟨true, by simp⟩ Chigh (-1) (N.bias n)
      simpa only [pairAtom, observe, neg_one_mul, sub_eq_add_neg, add_comm] using h
    · simp only [if_neg hnj]
      have h := independentAction_expectation_affine_indicator
        (fun k : {k : Bool // k ≠ false} => σ k (observe recipient last (pairAtom n j) k))
        ⟨true, by simp⟩ Chigh (N.wire n j) 0
      simpa only [pairAtom, observe, add_zero] using h
  · by_cases hl : a = Rlow
    · subst a
      simp [pairAtom, atomPayoff, Elaboration.insertAction, GateExtension.helperPayoff, hh]
    · simp only [pairAtom, atomPayoff, Elaboration.insertAction, GateExtension.helperPayoff,
        hh, hl, ↓reduceDIte, Bool.true_eq_false, ↓reduceIte]
      exact opponent_constant p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv
        σ false (pairAtom n j) (-1)

theorem expectation_output_pair (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy) (n j : Fin M) (a : B) :
    atomExpectation p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ true a (pairAtom n j) =
      if n = j then
        if a = Chigh then (σ false (.inr n) Rhigh-1/2)/r
        else if a = Clow then 0 else -1
      else 0 := by
  classical
  by_cases hnj : n = j
  · subst j
    unfold atomExpectation
    simp only [pairAtom, atomPayoff, ↓reduceIte]
    by_cases hh : a = Chigh
    · subst a
      simp only [Elaboration.insertAction, GateExtension.helperPayoff, ↓reduceDIte,
        Bool.false_eq_true, ↓reduceIte]
      simp only [← mul_div_assoc, ← Finset.sum_div]
      congr 1
      have h := independentAction_expectation_affine_indicator
        (fun k : {k : Bool // k ≠ true} => σ k (observe recipient last (pairAtom n n) k))
        ⟨false, by simp⟩ Rhigh 1 (-(1/2))
      simpa only [pairAtom, observe, one_mul, ← sub_eq_add_neg] using h
    · by_cases hl : a = Clow
      · subst a
        simp [Elaboration.insertAction, GateExtension.helperPayoff, hh]
      · simp only [Elaboration.insertAction, GateExtension.helperPayoff, hh, hl,
          ↓reduceDIte, ↓reduceIte]
        exact opponent_constant p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv
          σ true (pairAtom n n) (-1)
  · simp [atomExpectation, pairAtom, atomPayoff, hnj]

@[simp] theorem expectation_output_passive (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy) (a : B) :
    atomExpectation p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ true a outputAtom = 0 := by
  simp [atomExpectation, outputAtom, atomPayoff]

theorem controller_numerator_atoms (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy) (n : Fin M) (a : A) :
    (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).expectedPayoffNumerator σ false (.inr n) a =
      (∑ t, (r/(totalWeight T M r varpi))*atomExpectation p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ false a (readAtom n t)) +
      ∑ j, (r/(totalWeight T M r varpi))*atomExpectation p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ false a (pairAtom n j) := by
  classical
  letI : DecidableEq (S ⊕ Fin M) := Classical.decEq _
  unfold Elaboration.expectedPayoffNumerator game
  rw [FiniteStateBuilder.build_interimNumerator (atomPrior p r varpi hr hv)
    (observe recipient last) (observe_reachable p recipient last hS hT r varpi hr hv)
    (atomPayoff g N Rhigh Rlow Chigh Clow r) (observe_injective recipient last)]
  change (∑ ω, if observe recipient last ω false = Sum.inr n then
    atomPrior p r varpi hr hv ω * atomExpectation p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ false a ω else 0) = _
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, observe, atomPrior_mass,
    rawWeight, readAtom, pairAtom]
  congr 1 <;> rw [Finset.sum_comm] <;> simp

theorem output_numerator_atoms (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy) (j : Fin M) (a : B) :
    (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).expectedPayoffNumerator σ true (.inr j) a =
      ∑ n, (r/(totalWeight T M r varpi))*atomExpectation p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ true a (pairAtom n j) := by
  classical
  letI : DecidableEq (T ⊕ Fin M) := Classical.decEq _
  unfold Elaboration.expectedPayoffNumerator game
  rw [FiniteStateBuilder.build_interimNumerator (atomPrior p r varpi hr hv)
    (observe recipient last) (observe_reachable p recipient last hS hT r varpi hr hv)
    (atomPayoff g N Rhigh Rlow Chigh Clow r) (observe_injective recipient last)]
  change (∑ ω, if observe recipient last ω true = Sum.inr j then
    atomPrior p r varpi hr hv ω * atomExpectation p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ true a ω else 0) = _
  have hpass := expectation_output_passive p recipient last hS hT g N Rhigh Rlow Chigh Clow
    r varpi hr hv σ a
  simp only [outputAtom] at hpass
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, observe, atomPrior_mass,
    rawWeight, pairAtom, hpass]

end KM.GateNetwork
