import KM.Nested.Grid
import KM.Nested.Averages

/-! A fresh coordinate in the uniform product kills every off-diagonal term.
The second-moment estimate is uniform in the deck resolution. -/
noncomputable section
namespace KM.Nested
open Classical

private theorem independent_square {D : Type} [Fintype D] [Nonempty D]
    {N : ℕ} (hN : 0 < N) (f : D → ℝ) (hf : avg f = 0)
    (B : ℝ) (hB : avg (fun u => (f u)^2) ≤ B) :
    avg (fun w : Fin N → D => (avg fun k => f (w k))^2) ≤ B / N := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have cross (k l : Fin N) (hne : l ≠ k) :
      avg (fun w : Fin N → D => f (w k) * f (w l)) = 0 := by
    rw [avg_resample k]
    simp only [Function.update_self, Function.update_of_ne hne, avg_const_mul,
      avg_mul_const, hf, zero_mul]
  have inner (k : Fin N) :
      (∑ l, avg (fun w : Fin N → D => f (w k) * f (w l))) ≤ B := by
    rw [Finset.sum_eq_single k (fun l _ h => cross k l h) (by simp)]
    simpa only [sq, avg_eval] using
      (avg_eval k (fun u => (f u)^2)).trans_le hB
  have total : avg (fun w : Fin N → D => (∑ k, f (w k))^2) ≤ (N:ℝ) * B := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum, avg_sum]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun k _ => inner k)
  have form (w : Fin N → D) :
      (avg fun k => f (w k))^2 = (∑ k, f (w k))^2 * ((N:ℝ)^2)⁻¹ := by
    rw [avg, Fintype.card_fin, div_pow, div_eq_mul_inv]
  simp_rw [form]
  rw [avg_mul_const]
  refine (mul_le_mul_of_nonneg_right total (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)).trans_eq ?_
  field_simp

variable {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]

theorem momentStatement_proved : MomentStatement A := by
  intro N J hN hJ b c
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero J := ⟨hJ.ne'⟩
  let f := fun j : Fin J => grid (Fintype.card I) b j - b
  have hmean : avg (fun u : Card A J => f (u c)) = 0 := by
    rw [avg_eval c f]
    simp only [f, sub_eq_add_neg, avg_add, avg_const,
      gridMeanStatement_proved (Fintype.card I) J hJ b, add_neg_cancel]
  have hvar : avg (fun u : Card A J => (f (u c))^2) ≤ 4 * (Fintype.card I : ℝ)^2 :=
    (avg_eval c (fun j => (f j)^2)).trans_le (gridVarianceStatement_proved _ J hJ b)
  have hv (w : Word A N J) : v b w c - b = avg (fun k => f (w k c)) := by
    simp only [v, f, shock, sub_eq_add_neg, avg_add, avg_const]
  simp_rw [hv]
  exact independent_square hN _ hmean _ hvar

theorem chebyshevStatement_proved : ChebyshevStatement A := by
  intro N J hN hJ b hb c
  have hpoint (x : ℝ) : (if 0 ≤ x ∧ x ≤ 2*b then (0:ℝ) else 1) * b^2 ≤ (x-b)^2 := by
    split
    · simpa using sq_nonneg (x-b)
    · rename_i hout
      push Not at hout
      rcases le_total 0 x with hx | hx
      · nlinarith [hout hx]
      · nlinarith
  rw [div_mul_eq_div_div, le_div_iff₀ (sq_pos_of_pos hb), ← avg_mul_const]
  exact (avg_mono fun w : Word A N J => hpoint (v b w c)).trans
    (momentStatement_proved A N J hN hJ b c)

end KM.Nested
