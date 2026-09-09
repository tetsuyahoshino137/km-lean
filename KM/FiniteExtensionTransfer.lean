import KM.FiniteExtension
import KM.HelperIncentives

/-! Restrict every equilibrium of an extended game to its passive old helper
subsystem. Old zero-payoff original types require no equilibrium selection. -/
noncomputable section
open scoped BigOperators
namespace KM.Elaboration
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A)

theorem normal_zero_numerator (i : I) (ti : E.Types i) (hn : E.IsNormal 0 i ti)
    (σ : E.Strategy) (a : A i) : E.expectedPayoffNumerator σ i ti a = 0 := by
  classical
  suffices h : ∀ t, E.interimNumerator σ i ti a t=0 by
    simp [expectedPayoffNumerator, h]
  intro t
  unfold interimNumerator
  by_cases ht : t i=ti
  · rw [if_pos ht]
    by_cases hp : E.prior t=0
    · simp [hp]
    · have hpos : 0 < E.prior t := lt_of_le_of_ne (E.prior.nonneg t) (Ne.symm hp)
      have hz : E.payoffAtState σ i a t=0 := by
        unfold payoffAtState
        apply Finset.sum_eq_zero
        intro b _
        rw [hn t ht hpos]
        simp
      rw [hz, mul_zero]
  · simp [ht]
end KM.Elaboration

namespace KM.FiniteExtension
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
  {H : I → Type} [∀ i, Fintype (H i)] {X : Type} [Fintype X]
local instance extensionTransferIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance extensionTransferPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (o : X → ∀ i, Types E H i)
  (hnew : ∀ (i : I) (h : H i), ∃ x, o x i = .inr h)
  (w : X → ℝ) (hw : ∀ x, 0 < w x)
  (u : I → ActionProfile I A → Atom E (X := X) → ℝ)
  (ho : Function.Injective o) (hfresh : ∀ x, ∃ (i : I) (h : H i), o x i = .inr h)

include ho hfresh in
theorem numerator_atoms (σ : (game E o hnew w hw u).Strategy)
    (i : I) (ti : Types E H i) (a : A i) :
    (game E o hnew w hw u).expectedPayoffNumerator σ i ti a =
      ∑ ω, if observe E o ω i = ti then atomPrior E w hw ω *
        (∑ b : E.OpponentAction i, (∏ j : {j : I // j ≠ i}, σ j (observe E o ω j) (b j)) *
          u i (E.insertAction i a b) ω) else 0 := by
  convert FiniteStateBuilder.build_interimNumerator _ _ _ _ (observe_injective E o ho hfresh) σ i ti a using 1
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : observe E o ω i=ti
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h]

include ho hfresh in
theorem old_numerator (σ : (game E o hnew w hw u).Strategy)
    (i : I) (ti : E.Types i) (a : A i)
    (hbase : ∀ t : E.State, t i=ti → ∀ v, u i v (.inl t)=E.payoff i v t)
    (hpassive : ∀ x, o x i=.inl ti → ∀ v, u i v (.inr x)=0) :
    (game E o hnew w hw u).expectedPayoffNumerator σ i (.inl ti) a =
      E.expectedPayoffNumerator (restrict E o hnew w hw u σ) i ti a/normalizer w := by
  rw [numerator_atoms E o hnew w hw u ho hfresh, Fintype.sum_sum_type]
  have hxzero : (∑ x : X, if observe E o (.inr x) i = .inl ti then atomPrior E w hw (.inr x) *
      (∑ b : E.OpponentAction i, (∏ j : {j : I // j ≠ i}, σ j (observe E o (.inr x) j) (b j)) *
        u i (E.insertAction i a b) (.inr x)) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : o x i=.inl ti
    · simp only [observe, if_pos hx]
      simp_rw [hpassive x hx, mul_zero]
      simp
    · simp only [observe, if_neg hx]
  rw [hxzero, add_zero]
  unfold Elaboration.expectedPayoffNumerator
  rw [tsum_fintype, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i=ti
  · simp only [observe, Sum.inl.injEq, if_pos ht, atomPrior_mass, rawWeight,
      Elaboration.interimNumerator]
    have hu : (∑ b : E.OpponentAction i, (∏ j : {j : I // j ≠ i}, σ j (.inl (t j)) (b j)) *
        u i (E.insertAction i a b) (.inl t)) =
        E.payoffAtState (restrict E o hnew w hw u σ) i a t := by
      unfold Elaboration.payoffAtState
      apply Finset.sum_congr rfl
      intro b _
      rw [hbase t ht]
      rfl
    rw [hu]
    ring
  · simp [observe, ht, Elaboration.interimNumerator]

include ho hfresh in
/-- This is a restriction of each given equilibrium, not the selection of an
unrelated equilibrium of another game. The original zero types are automatic BR. -/
theorem restrict_bne (S : (i : I) → Set (E.Types i))
    (hzero : ∀ i ti, ti ∈ S i → E.IsNormal 0 i ti)
    (hbase : ∀ i ti, ti ∉ S i → ∀ t : E.State, t i=ti → ∀ v,
      u i v (.inl t)=E.payoff i v t)
    (hpassive : ∀ i ti, ti ∉ S i → ∀ x, o x i=.inl ti → ∀ v, u i v (.inr x)=0)
    (σ : (game E o hnew w hw u).Strategy) (hσ : (game E o hnew w hw u).IsBNE σ) :
    E.IsBNE (restrict E o hnew w hw u σ) := by
  intro i ti a ha b
  apply (E.interimPayoff_le_iff_numerator_le _ i ti b a).mpr
  by_cases ht : ti ∈ S i
  · rw [E.normal_zero_numerator i ti (hzero i ti ht), E.normal_zero_numerator i ti (hzero i ti ht)]
  · have h := ((game E o hnew w hw u).interimPayoff_le_iff_numerator_le σ i (.inl ti) b a).mp
      (hσ i (.inl ti) a ha b)
    rw [old_numerator E o hnew w hw u ho hfresh σ i ti b (hbase i ti ht) (hpassive i ti ht),
      old_numerator E o hnew w hw u ho hfresh σ i ti a (hbase i ti ht) (hpassive i ti ht)] at h
    exact (div_le_div_iff_of_pos_right (normalizer_pos w hw)).mp h

#print axioms restrict_bne
end KM.FiniteExtension
