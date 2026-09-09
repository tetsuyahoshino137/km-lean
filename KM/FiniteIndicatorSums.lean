import Mathlib

/-! Finite selector sums for arbitrary proof-irrelevant decisions. -/
noncomputable section
namespace KM
open scoped BigOperators

theorem ite_to_classical (p : Prop) [d : Decidable p] (a b : ℝ) :
    @ite ℝ p d a b = @ite ℝ p (Classical.propDecidable p) a b := by
  classical
  by_cases h : p <;> simp [h]

theorem sum_select_pair {T U : Type} [Fintype T] [Fintype U]
    (x : T) (y : U) (f : T → U → ℝ)
    {d : ∀ a b, Decidable (a=x ∧ b=y)} :
    (∑ a, ∑ b, @ite ℝ (a=x ∧ b=y) (d a b) (f a b) 0)=f x y := by
  classical
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      exact if_neg (fun h => hb h.2)
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg (fun h => ha h.1)
  · simp

theorem sum_select_outer_inner {T U V : Type} [Fintype T] [Fintype U] [Fintype V]
    (x : T) (z : V) (f : T → U → V → ℝ)
    {d : ∀ a c, Decidable (a=x ∧ c=z)} :
    (∑ a, ∑ b, ∑ c, @ite ℝ (a=x ∧ c=z) (d a c) (f a b c) 0)=∑ b, f x b z := by
  classical
  rw [Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single z]
    · simp
    · intro c _ hc
      exact if_neg (fun h => hc h.2)
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro c _
    exact if_neg (fun h => ha h.1)
  · simp

end KM
