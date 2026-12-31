import KM.PartA.Comparison

noncomputable section
open Classical
namespace KM.PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

theorem err_nonneg (A : I → Type) [∀ i, Fintype (A i)] (H J k : ℕ) :
    0 ≤ errA A H J k := by
  unfold errA alpha
  positivity

theorem err_step (A : I → Type) [∀ i, Fintype (A i)] {H J k : ℕ} (hk : k < H) :
    errA A H J k = 2 * (Fintype.card I : ℝ) * errA A H J (k+1) := by
  unfold errA
  rw [show H+1-k = H+1-(k+1)+1 by omega, pow_succ]
  ring

theorem mix_step {H k : ℕ} (hk : k < H) {e n p a b : ℝ}
    (he : 0 ≤ e) (hn : 1 ≤ n) (hp : p ≤ 2 * e)
    (ha : a ≤ n * p) (hb : b ≤ 2 * e) :
    1 / ((H+1-k : ℕ) : ℝ) * a + ((H-k : ℕ) : ℝ) / ((H+1-k : ℕ) : ℝ) * b ≤
      2 * n * e := by
  have ht : 0 < H+1-k := by omega
  have hsum : 1 / ((H+1-k : ℕ) : ℝ) + ((H-k : ℕ) : ℝ) / ((H+1-k : ℕ) : ℝ) = 1 := by
    rw [← add_div, div_eq_iff (by positivity), one_mul]
    exact_mod_cast (show 1 + (H-k) = H+1-k by omega)
  have h1 : a ≤ 2 * n * e := by
    exact ha.trans ((mul_le_mul_of_nonneg_left hp (by linarith)).trans (le_of_eq (by ring)))
  have h2 : b ≤ 2 * n * e := by nlinarith
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
  rw [← add_mul, hsum, one_mul]

theorem stepStatement_proved : StepStatement (A := A) := by
  intro hI hA g H J inst v E σ τ k hk ih s t hx p m e
  letI : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hI)
  have dec := decompositionStatement_proved (Sig A J) H (Priv A J) A
  have hm := wordMatchingStatement_proved hI hA g H J v σ τ s t hk.le
  have hloss : loss J m ≤ p / 2 := hm.2.2.2
  have he : 0 ≤ e := err_nonneg A H J (k+1)
  have hc : tv (cont σ s) (cont τ t) ≤ loss J m + e := by
    have ha := averaging_sig J m (fun z => mu σ (extend s z)) (fun z => mu τ (extend t z))
      (fun z => (dec σ (extend s z) hk).2.2.2.2.1) (fun z => (dec τ (extend t z) hk).2.2.2.2.1)
    refine ha.trans (add_le_add_left (fraction_bound _ _ he ?_) _)
    intro z hz
    exact ih _ _ (matched_close hI hA v σ τ s t hk.le hx z hz)
  obtain ⟨hs,ms⟩ := (dec σ s hk.le).2.1 hk
  obtain ⟨ht,mt⟩ := (dec τ t hk.le).2.1 hk
  have hp : p ≤ tv (cont σ s) (cont τ t) := by
    apply ciSup_le
    intro i
    rw [← ms i, ← mt i]
    exact marginal_tv_le _ _ _
  have hp' := hp.trans hc
  have hp2 : p ≤ 2 * e := by linarith only [hp',hloss]
  have hl : loss J m ≤ e := by linarith only [hp2,hloss]
  refine ⟨hc, hp, hp', add_le_add_right hloss e, hp2, hl, ?_⟩
  rw [err_step A hk]
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  exact (tv_two_terms _ _ _ _ _ _ (by positivity) (by positivity) hs ht).trans
    (mix_step hk he hn hp2 hm.2.1 (by linarith only [hc, hl]))

theorem comparisonStatement_proved : ComparisonStatement (A := A) := by
  intro hI hA g H J inst v E σ τ hσ hτ k hk
  refine Nat.decreasingInduction (motive := fun j _ => comparedAt v σ τ j) ?_ ?_ hk
  · intro j hj ih s t hx
    exact (stepStatement_proved hI hA g H J v σ τ hj ih s t hx).2.2.2.2.2.2
  · intro s t hx
    exact (lastWordStatement_proved hI hA g H J v σ τ hσ hτ s t hx).2.2

theorem outcomeBoundStatement_proved : OutcomeBoundStatement (A := A) := by
  intro hI hA g H J inst v E σ τ hσ hτ
  let s : Word (Sig A J) 0 := Fin.elim0
  have hx : closeX v σ τ s s := by
    intro d
    have hc := cumulativeStatement_proved g (width g) H J (NeZero.pos _) v
    rw [(hc σ).1, (hc τ).1]
    simp
  have h := comparisonStatement_proved hI hA g H J v σ τ hσ hτ 0 (Nat.zero_le H) s s hx
  have ho := emptyOutcomeStatement_proved g (width g) H J (NeZero.pos _) v
  rw [ho σ s, ho τ s] at h
  exact h

end KM.PartA
