import KM.Nested.Averages

/-!
# Prefixes, completions and forecasts

A full list splits bijectively at any prescribed depth. We use this to
remove dummy draws from the two sides of the construction. The averaging
identity concerns individual forecasts; the product is formed afterward.
-/

noncomputable section
namespace KM.Nested
open Classical

variable {I : Type} {A : I → Type} {N J : ℕ}
variable [Fintype I] [∀ i, Fintype (A i)]

theorem deck_size : DeckStatement A N J := by
  constructor <;> simp only [Card, Word, Fintype.card_fun, Fintype.card_fin, ActionProfile]

/-- Restriction to the first k slots and the remaining slots. -/
def splitWord (A : I → Type) (N J k : ℕ) (hk : k ≤ N) :
    Word A N J ≃ (Fin k → Card A J) × (Fin (N-k) → Card A J) where
  toFun w := (fun i => w ⟨i.val, by omega⟩, fun i => w ⟨i.val + k, by omega⟩)
  invFun p := fun i => if h : i.val < k then p.1 ⟨i.val,h⟩ else p.2 ⟨i.val - k, by omega⟩
  left_inv := by
    intro w
    funext i
    dsimp
    split
    · rfl
    · congr 1; ext; simp; omega
  right_inv := by
    rintro ⟨s,t⟩
    apply Prod.ext <;> funext i <;> dsimp
    · rw [dif_pos i.isLt]
    · rw [dif_neg (by omega)]
      congr 1; ext; simp

theorem suffix_eq [NeZero J] : SuffixStatement A N J := by
  intro k hk s f
  let e := splitWord A N J k hk
  have he := avg_equiv e.symm (fun t => f (splice k s t))
  rw [← he, avg_pair]
  have h (p : Fin k → Card A J) (t : Fin (N-k) → Card A J) :
      splice k s (e.symm (p,t)) = fillSuffix k s t := by
    funext i
    by_cases hi : i.val < k <;> simp [splice, e, splitWord, fillSuffix, hi]
  simp only [h, avg_const]

theorem Q_prob [NeZero J] : QProbStatement A N J := by
  intro σ k s i
  constructor
  · intro a
    exact avg_nonneg (fun t => (σ i (splice k s t)).nonneg a)
  · unfold Q
    rw [← avg_sum (fun a t => σ i (splice k s t) a)]
    simp only [DiscreteProb.finite_total, avg_const]

theorem Q_terminal [NeZero J] : QTerminalStatement A N J := by
  intro σ s i a
  have h (t : Fin (N-N) → Card A J) : fillSuffix N s t = s := by
    funext l
    simp only [fillSuffix, dif_pos l.isLt]
  rw [Q, suffix_eq N le_rfl s (fun t => σ i t a)]
  simp only [h, avg_const]

theorem Q_child [NeZero J] : QChildStatement A N J := by
  intro σ k hk s i a
  have he (u : Card A J) (w : Word A N J) :
      splice k s (Function.update w ⟨k,hk⟩ u) = splice (k+1) (child k s u) w := by
    funext l
    by_cases h : l.val = k
    · have hl : l = ⟨k,hk⟩ := Fin.ext h
      subst l
      simp [splice, child]
    · have hl : l ≠ ⟨k,hk⟩ := fun he => h (congrArg Fin.val he)
      simp only [splice, child, Function.update_of_ne hl, if_neg h,
        show l.val < k + 1 ↔ l.val < k by omega]
  unfold Q
  rw [avg_resample (D := Fin N) ⟨k,hk⟩]
  simp only [he]

/-- Neither forecast reads the unused suffix of its representative. -/
theorem P_congr_prefix (σ : Policy A N J) (k : ℕ) (s t : Word A N J)
    (h : ∀ l : Fin N, l.val < k → s l = t l) : P σ k s = P σ k t := by
  have he (w : Word A N J) : splice k s w = splice k t w := by
    funext l
    by_cases hl : l.val < k <;> simp [splice, hl, h]
  unfold P
  congr 1
  funext i a
  simp only [Q, he]

theorem X_zero : XZeroStatement A N J := by
  intro b σ s c
  simp [X]

theorem X_child : XChildStatement A N J := by
  intro b σ k hk s u c
  have hp (l : ℕ) (hl : l ≤ k) : P σ l (child k s u) = P σ l s := by
    apply P_congr_prefix
    intro j hj
    simp only [child, if_neg (show j.val ≠ k by omega)]
  have h (l : Fin N) :
      (if l.val < k+1 then P σ l.val (child k s u) c + shock b (child k s u l) c else 0) =
      (if l.val < k then P σ l.val s c + shock b (s l) c else 0) +
      (if l = ⟨k,hk⟩ then P σ k s c + shock b u c else 0) := by
    by_cases h : l.val = k
    · have hl : l = ⟨k,hk⟩ := Fin.ext h
      subst l
      simp [hp k le_rfl, show child k s u ⟨k,hk⟩ = u by simp [child]]
    · have hl : l ≠ ⟨k,hk⟩ := fun he => h (congrArg Fin.val he)
      rw [if_neg hl, add_zero, show child k s u l = s l by simp [child,h]]
      by_cases hm : l.val < k
      · rw [if_pos hm, if_pos (by omega), hp l.val hm.le]
      · rw [if_neg hm, if_neg (by omega)]
  simp only [X, h, Finset.sum_add_distrib, Fintype.sum_ite_eq', add_assoc]

theorem X_final : XFinalStatement A N J := by
  intro b σ w c
  simp only [X, v, avg, Fin.isLt, if_true, Finset.sum_add_distrib, Fintype.card_fin, add_div]

end KM.Nested
