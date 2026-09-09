import KM.NormalFiniteExtension

/-! New helpers' full expected numerators are exactly their added-state sums;
old states and original payoff assignments disappear from these sums. -/
noncomputable section
namespace KM.FiniteExtension
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
  {H : I → Type} [∀ i, Fintype (H i)] {X : Type} [Fintype X]
local instance normalNumeratorIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance normalNumeratorPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (o : X → ∀ i, Types E H i) (S : (i : I) → Set (E.Types i))
  (g : BaseGame I A) (v : I → ActionProfile I A → X → ℝ)
  (hnew : ∀ (i : I) (h : H i), ∃ x, o x i = .inr h)
  (w : X → ℝ) (hw : ∀ x, 0 < w x)
  (ho : Function.Injective o) (hfresh : ∀ x, ∃ (i : I) (h : H i), o x i = .inr h)

include ho hfresh in
theorem fresh_numerator (σ : (game E o hnew w hw (normalPayoff E o S g v)).Strategy)
    (i : I) (h : H i) (a : A i) :
    (game E o hnew w hw (normalPayoff E o S g v)).expectedPayoffNumerator σ i (.inr h) a =
      (∑ x, if o x i=.inr h then w x *
        (∑ b : E.OpponentAction i, (∏ j : {j : I // j ≠ i}, σ j (o x j) (b j)) *
          v i (E.insertAction i a b) x) else 0)/normalizer w := by
  rw [numerator_atoms E o hnew w hw (normalPayoff E o S g v) ho hfresh,
    Fintype.sum_sum_type]
  simp only [observe, Sum.inl_ne_inr, ↓reduceIte, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : o x i=.inr h
  · simp only [if_pos hx, normalPayoff, hx, atomPrior_mass, rawWeight]
    simp only [↓reduceIte]
    ring
  · simp only [if_neg hx, zero_div]

#print axioms fresh_numerator
end KM.FiniteExtension
