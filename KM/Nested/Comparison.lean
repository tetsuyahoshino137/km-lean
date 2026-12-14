import KM.Nested.Pairing
import KM.Nested.NearTies

/-!
# Backward and forward comparison

The first pass allows different groups separated by an arbitrary prefix
distance. The second always appends the same card. Their only behavioral
input is support optimality at full lists.
-/

noncomputable section
open Classical Finset
namespace KM.Nested

/-- Charge one on the wrapped part. A nonnegative majorant defined on
all cards controls the rest, either a strip indicator or a constant. -/
private theorem average_boundary {U : Type} [Fintype U] [DecidableEq U]
    (B : Finset U) (f g : U → ℝ) (hf : ∀ u, f u ≤ 1)
    (hg : ∀ u, 0 ≤ g u) (hgood : ∀ u ∉ B, f u ≤ g u) :
    avg f ≤ B.card / (Fintype.card U : ℝ) + avg g := by
  have h (u : U) : f u ≤ (if u ∈ B then (1:ℝ) else 0) + g u := by
    split_ifs with hu
    · exact (hf u).trans (le_add_of_nonneg_right (hg u))
    · rw [zero_add]
      exact hgood u hu
  apply (avg_mono h).trans_eq
  rw [avg_add]
  simp [avg]

variable {I : Type} [Fintype I]

theorem err_nonneg (A : I → Type) [∀ i, Fintype (A i)] (J m : ℕ) : 0 ≤ err A J m := by
  induction m with
  | zero => simp [err]
  | succ m ih =>
    cases m with
    | zero => rw [err]; positivity
    | succ m => rw [err]; positivity

theorem err_mono (A : I → Type) [∀ i, Fintype (A i)] (J : ℕ) : Monotone (err A J) := by
  apply monotone_nat_of_le_succ
  intro m
  cases m with
  | zero =>
    rw [err]
    exact err_nonneg A J 1
  | succ m =>
    conv => rhs; rw [err]
    have ht : 0 ≤ 2 * (Fintype.card (ActionProfile I A) : ℝ) / J := by positivity
    linarith only [ht, err_nonneg A J (m+1)]

section LastCard
variable {A : I → Type} [∀ i, Fintype (A i)] {N J : ℕ}

private def rows (g : BaseGame I A) (i : I) (a : A i) (c : ActionProfile I A) : ℝ :=
  g i (Function.update c i a)

private theorem rows_differ {g : BaseGame I A} (h : g ∉ V3.exceptionalGames) (i : I) :
    ∀ a z, a ≠ z → ∃ c, rows g i a c ≠ rows g i z c := by
  intro a z haz
  by_contra! he
  exact h ⟨i, a, z, haz, he⟩

private theorem diff_value (g : BaseGame I A) (i : I) (a z : A i) (x : ActionProfile I A → ℝ) :
    (∑ c, x c * rowDiff (rows g i) a z c) = V g i a x - V g i z x := by
  simp only [V, rowDiff, rows, mul_sub, sum_sub_distrib]

private def origin (b : ℝ) (σ : Policy A N J) (k : ℕ) (s : Word A N J) (c : ActionProfile I A) : ℝ :=
  X b σ k s c + P σ k s c + b - 2 * Fintype.card I + step (Fintype.card I) J / 2

private theorem child_affine (b : ℝ) (σ : Policy A N J) (k : ℕ) (hk : k < N)
    (s : Word A N J) (u : Card A J) :
    X b σ (k+1) (child k s u) =
      fun c => origin b σ k s c + step (Fintype.card I) J * (u c).val := by
  funext c
  rw [X_child b σ k hk s u c]
  unfold shock grid origin
  ring

private theorem profile_nonempty [NeZero J] (σ : Policy A N J) (s : Word A N J) :
    Nonempty (ActionProfile I A) := by
  by_contra! he
  have h := (jointLaw_isProbability (Q_prob σ N s)).2
  letI : IsEmpty (∀ i, A i) := he
  simp at h

/-- Optimality gives the two signs, even if one or both actions tie.
No assumption about disjoint supports or pure mixing is needed. -/
private theorem last_mismatch [NeZero J] [Nonempty (ActionProfile I A)]
    {g : BaseGame I A} {b : ℝ} {σ τ : Policy A N J}
    (hσ : Optimal g b σ) (hτ : Optimal g b τ)
    (k : ℕ) (hk : k+1 = N) (s t : Word A N J) (u u' : Card A J) (i : I)
    (hclose : ∀ c, |X b σ (k+1) (child k s u) c - X b τ (k+1) (child k t u') c| <
      step (Fintype.card I) J)
    (hdiff : Q σ (k+1) (child k s u) i ≠ Q τ (k+1) (child k t u') i) :
    u ∈ nearCards (rows g i) J (origin b σ k s) (step (Fintype.card I) J) := by
  obtain ⟨a,z,ha,hz,haz⟩ := supportStatement_proved _ _ _
    (Q_prob σ _ _ i) (Q_prob τ _ _ i) hdiff
  rw [hk, Q_terminal σ _ i a] at ha
  rw [hk, Q_terminal τ _ i z] at hz
  apply mem_filter.mpr
  simp only [mem_univ, true_and]
  refine ⟨a, z, haz, ?_⟩
  rw [← child_affine b σ k (by omega) s u]
  apply tieStatement_proved _ _ _ _ _ _ hclose
  · rw [diff_value, hk]
    exact sub_nonneg.mpr (hσ i _ a ha z)
  · rw [diff_value, hk]
    exact sub_nonpos.mpr (hτ i _ z hz a)

end LastCard

variable [Nonempty I]

theorem lastStatement_proved (A : I → Type) [∀ i, Fintype (A i)] :
    LastStatement A := by
  intro N J _ _ g hgood b σ τ hσ hτ k hk s t
  have hk' : k < N := by omega
  obtain ⟨R, B, hb, hr⟩ := pairingStatement_proved A b σ τ k hk' s t
  letI : Nonempty (ActionProfile I A) := profile_nonempty σ s
  apply sup'_le
  intro i _
  let p (u : Card A J) := Q σ (k+1) (child k s u) i
  let q (u : Card A J) := Q τ (k+1) (child k t (R u)) i
  let Z := nearCards (rows g i) J (origin b σ k s) (step (Fintype.card I) J)
  let penalty (u : Card A J) := if u ∈ Z then (1:ℝ) else 0
  have hf (u) : tv (p u) (q u) ≤ 1 := tv_le_one (Q_prob σ _ _ i) (Q_prob τ _ _ i)
  have hmatch (u) (hu : u ∉ B) : tv (p u) (q u) ≤ penalty u := by
    by_cases hd : p u = q u
    · rw [hd, tv_self]
      unfold penalty
      split <;> norm_num
    · have hm : u ∈ Z := last_mismatch hσ hτ k hk s t u (R u) i (hr u hu) hd
      unfold penalty
      rw [if_pos hm]
      exact hf u
  have hp : avg penalty ≤ (2 * (Fintype.card (ActionProfile I A) : ℝ) + 1) * maxPairs A / J := by
    have hc := nearCountStatement_proved _ _ _ (rows_differ hgood i) J (NeZero.pos _)
      (origin b σ k s) _ (grid_step_pos I J)
    have hd : (fun x y : ActionProfile I A => Classical.propDecidable (x = y)) =
        (inferInstance : DecidableEq (ActionProfile I A)) := Subsingleton.elim _ _
    rw [hd] at hc
    have he : avg penalty = (Z.card : ℝ) / Fintype.card (Card A J) := by simp [avg, penalty]
    rw [he]
    apply hc.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Nat.cast_le.mpr (le_sup (f := fun j => (Fintype.card (A j)).choose 2) (mem_univ i))
  apply (convexStatement_proved A σ τ k hk' s t R i).trans
  apply (average_boundary B _ penalty hf (fun u => by unfold penalty; split <;> norm_num) hmatch).trans
  exact add_le_add hb hp

theorem stepStatement_proved (A : I → Type) [∀ i, Fintype (A i)] :
    StepStatement A := by
  intro N J _ _ b σ τ k hk ih s t
  have hk' : k < N := by omega
  obtain ⟨R, B, hb, hr⟩ := pairingStatement_proved A b σ τ k hk' s t
  let e := 2 * (Fintype.card (ActionProfile I A) : ℝ) / J + err A J (N-(k+1))
  have he : 0 ≤ e := add_nonneg (by positivity) (err_nonneg A J _)
  apply sup'_le
  intro i _
  let f (u : Card A J) := tv (Q σ (k+1) (child k s u) i) (Q τ (k+1) (child k t (R u)) i)
  have hf (u) : f u ≤ 1 := tv_le_one (Q_prob σ _ _ i) (Q_prob τ _ _ i)
  have hmatch (u) (hu : u ∉ B) : f u ≤ e := by
    apply (player_le_gap σ τ (k+1) (child k s u) (child k t (R u)) i).trans
    apply (ih _ _).trans
    exact add_le_add_right (newRStatement_proved A b σ τ _ _ _ (hr u hu)) _
  apply (convexStatement_proved A σ τ k hk' s t R i).trans
  apply (average_boundary B f (fun _ => e) hf (fun _ => he) hmatch).trans
  rw [avg_const, add_assoc]
  exact add_le_add_right hb _

/-- Descend from depth N−1. This also handles N = 1 directly. -/
theorem backwardStatement_proved (A : I → Type) [∀ i, Fintype (A i)] :
    BackwardStatement A := by
  intro N J _ _ g hgood b σ τ hσ hτ k hk
  let T (l : ℕ) := ∀ s t : Word A N J,
    gap σ τ l s t ≤ radius b σ τ l s t + err A J (N-l)
  refine Nat.decreasingInduction' (P := T) (n := N-1) (m := k) ?_ (by omega) ?_
  · intro l hl _ ih s t
    have H := stepStatement_proved A b σ τ l (by omega) ih s t
    have he : err A J (N-l) =
        2 * (2 * (Fintype.card (ActionProfile I A) : ℝ) / J + err A J (N-(l+1))) := by
      have eq : N-l = (N-(l+2))+2 := by omega
      rw [eq, err, show N-(l+2)+1 = N-(l+1) by omega]
    rw [he]
    linarith only [H]
  · intro s t
    have H := lastStatement_proved A g hgood b σ τ hσ hτ (N-1) (by omega) s t
    have he : err A J (N-(N-1)) =
        2 * ((2 * (Fintype.card (ActionProfile I A) : ℝ) + 1) * maxPairs A / J) := by
      rw [show N-(N-1) = 1 by omega, err]
      ring
    rw [he]
    linarith only [H]

/-- With identical cards the shock cancels exactly, leaving the change
before either card was added. -/
private theorem same_card {A : I → Type} [∀ i, Fintype (A i)] {N J : ℕ}
    [NeZero N] [NeZero J] (b : ℝ) (σ τ : Policy A N J) (k : ℕ) (hk : k < N)
    (s : Word A N J) :
    radius b σ τ (k+1) s s ≤ radius b σ τ k s s + gap σ τ k s s := by
  let u := s ⟨k,hk⟩
  have he : child k s u = s := by
    funext l
    unfold child
    split
    · rename_i hl
      exact congrArg s (Fin.ext hl.symm)
    · rfl
  have H (c : ActionProfile I A) :
      |X b σ (k+1) s c - X b τ (k+1) s c| = |delta b σ τ k s s c| := by
    have hs := X_child b σ k hk s u c
    have ht := X_child b τ k hk s u c
    rw [he] at hs ht
    rw [hs, ht, add_sub_add_right_eq_sub, abs_sub_comm, delta]
  unfold radius
  simp only [H]
  rw [div_le_iff₀ (by positivity), mul_comm _ (2 * (Fintype.card I : ℝ))]
  exact deltaStatement_proved A b σ τ k s s

theorem forwardStatement_proved (A : I → Type) [∀ i, Fintype (A i)] :
    ForwardStatement A := by
  intro N J _ _ g hgood b σ τ hσ hτ k hk s
  have hb (l : ℕ) (hl : l < N) : gap σ τ l s s ≤ radius b σ τ l s s + err A J N :=
    (backwardStatement_proved A g hgood b σ τ hσ hτ l hl s s).trans
      (add_le_add_left (err_mono A J (Nat.sub_le N l)) _)
  have hr : radius b σ τ k s s ≤ ((2:ℝ)^k - 1) * err A J N := by
    induction k with
    | zero =>
      simp only [radius, X_zero b σ s, X_zero b τ s, sub_self, abs_zero, sum_const_zero,
        zero_div, pow_zero, zero_mul, le_refl]
    | succ k ih =>
      have hk' : k < N := by omega
      apply (same_card b σ τ k hk' s).trans
      rw [pow_succ]
      linarith only [hb k hk', ih hk']
  linarith only [hr, hb k hk]

end KM.Nested
