import KM.Nested.GridMatch
import KM.Nested.Forecast

/-! # Pairing the children of two arbitrary groups -/

noncomputable section
open Finset Classical
namespace KM.Nested

private theorem tv_mean {U D : Type} [Fintype U] [Fintype D] (p q : U → D → ℝ) :
    tv (fun d => avg (fun u => p u d)) (fun d => avg (fun u => q u d)) ≤
      avg (fun u => tv (p u) (q u)) := by
  have h := tv_actionMeasure_le (fun _ : U => (1:ℝ) / Fintype.card U) p q (fun _ => by positivity)
  have he (f : U → D → ℝ) : actionMeasure (fun _ : U => (1:ℝ) / Fintype.card U) f =
      fun d => avg (fun u => f u d) := by
    funext d
    simp only [avg, actionMeasure, one_div_mul_eq_div, ← Finset.sum_div]
  rw [he, he] at h
  simpa only [avg, one_div_mul_eq_div, ← Finset.sum_div] using h

variable {I : Type} [Fintype I]

theorem convexStatement_proved (A : I → Type) [∀ i, Fintype (A i)] :
    ConvexStatement A := by
  intro N J _ _ σ τ k hk s t R i
  let p (u : Card A J) := Q σ (k+1) (child k s u) i
  let q (u : Card A J) := Q τ (k+1) (child k t u) i
  have hp : Q σ k s i = fun d => avg (fun u => p u d) := funext (Q_child σ k hk s i)
  have hq : Q τ k t i = fun d => avg (fun u => q (R u) d) := by
    funext d
    exact (Q_child τ k hk t i d).trans (avg_equiv R (fun u => q u d)).symm
  rw [hp,hq]
  exact tv_mean p (fun u => q (R u))

theorem newRStatement_proved (A : I → Type) [∀ i, Fintype (A i)] :
    NewRStatement A := by
  intro N J b σ τ k s t hclose
  unfold radius
  by_cases he : Fintype.card I = 0
  · rw [he, Nat.cast_zero, mul_zero, div_zero]
    positivity
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Nat.pos_of_ne_zero he
  apply (div_le_div_of_nonneg_right (sum_le_sum (fun c _ => (hclose c).le)) (by positivity)).trans_eq
  rw [sum_const, card_univ, nsmul_eq_mul, step]
  change (Fintype.card (ActionProfile I A) : ℝ) * _ / _ = _
  field_simp
  ring

variable [Nonempty I]

theorem grid_step_pos (I : Type) [Fintype I] [Nonempty I] (J : ℕ) [NeZero J] :
    0 < step (Fintype.card I) J := by
  have hJ := NeZero.pos J
  unfold step
  positivity

theorem player_le_gap {A : I → Type} [∀ i, Fintype (A i)] {N J : ℕ}
    (σ τ : Policy A N J) (k : ℕ) (s t : Word A N J) (i : I) :
    tv (Q σ k s i) (Q τ k t i) ≤ gap σ τ k s t :=
  le_sup' (fun i => tv (Q σ k s i) (Q τ k t i)) (mem_univ i)

theorem productGapStatement_proved (A : I → Type) [∀ i, Fintype (A i)] :
    ProductGapStatement A := by
  intro N J _ _ σ τ k s t
  refine ⟨tv_jointLaw_le_sum (Q_prob σ k s) (Q_prob τ k t), ?_⟩
  apply (sum_le_sum (fun i _ => player_le_gap σ τ k s t i)).trans_eq
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem deltaStatement_proved (A : I → Type) [∀ i, Fintype (A i)] :
    DeltaStatement A := by
  intro N J _ _ b σ τ k s t
  have hn : (0:ℝ) < Fintype.card I := by positivity
  obtain ⟨hp,hs⟩ := productGapStatement_proved A σ τ k s t
  have hp' := hp.trans hs
  unfold tv at hp'
  have he : (∑ c, |X b σ k s c - X b τ k t c|) =
      2 * Fintype.card I * radius b σ τ k s t :=
    (mul_div_cancel₀ _ (by positivity : (2:ℝ) * Fintype.card I ≠ 0)).symm
  calc
    _ ≤ ∑ c, (|X b σ k s c - X b τ k t c| + |P σ k s c - P τ k t c|) := by
      apply sum_le_sum
      intro c _
      rw [delta, abs_sub_comm, add_sub_add_comm]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib, he]
      linarith only [hp']

/-- Equal-sized remainders of the two decks are paired by the wrapped
part of R. The coefficient one half uses J h = 4 n exactly. -/
theorem pairingStatement_proved (A : I → Type) [∀ i, Fintype (A i)] :
    PairingStatement A := by
  intro N J _ _ b σ τ k hk s t
  have hh := grid_step_pos I J
  obtain ⟨R, B, hb, hr⟩ := gridMatchStatement_proved (ActionProfile I A)
    J (NeZero.pos _) _ hh (delta b σ τ k s t)
  have hd : (fun x y : ActionProfile I A => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (ActionProfile I A)) := Subsingleton.elim _ _
  rw [hd] at hb
  refine ⟨R,B, hb.trans ?_, ?_⟩
  · have hj : (J:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
    have hw : J * step (Fintype.card I) J = 4 * (Fintype.card I : ℝ) :=
      mul_div_cancel₀ _ hj
    rw [hw, div_le_iff₀ (by positivity)]
    exact (deltaStatement_proved A b σ τ k s t).trans_eq (by ring)
  intro u hu c
  rw [X_child b σ k hk s u c, X_child b τ k hk t (R u) c, abs_sub_comm]
  apply lt_of_eq_of_lt _ (hr u hu c)
  congr 1
  unfold delta shock grid
  ring

end KM.Nested
