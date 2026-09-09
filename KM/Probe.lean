import KM.Gate

/-! The uniform probe reading estimate of `lem:actuator`, Step 2,
260908main5.tex lines 1371–1381.  This is a local incentive statement,
not yet a construction of a full elaboration or an actuator. -/

noncomputable section
open scoped BigOperators
namespace KM

theorem binaryBestResponse_eq_one {z d : ℝ} (h : BinaryBestResponse z d)
    (hd : 0 < d) : z = 1 := by
  rcases h with ⟨_, hz1, _, hzlow⟩
  by_contra hne
  have hz : z < 1 := lt_of_le_of_ne hz1 hne
  exact (not_le_of_gt hd) (hzlow hz)

theorem binaryBestResponse_eq_zero {z d : ℝ} (h : BinaryBestResponse z d)
    (hd : d < 0) : z = 0 := by
  rcases h with ⟨hz0, _, hzhigh, _⟩
  by_contra hne
  have hz : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hne)
  exact (not_le_of_gt hd) (hzhigh hz)

private theorem sum_fin_cutoff (Q k : ℕ) :
    (∑ n : Fin Q, if n.val < k then (1 : ℝ) else 0) = (min Q k : ℕ) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    by_cases h : Q < k
    · have hQk : Q ≤ k := h.le
      have hQk' : Q + 1 ≤ k := h
      simp [h, Nat.min_eq_left hQk, Nat.min_eq_left hQk', Nat.cast_add]
    · have hkQ : k ≤ Q := Nat.le_of_not_gt h
      have hkQ' : k ≤ Q + 1 := hkQ.trans (Nat.le_succ Q)
      simp [h, Nat.min_eq_right hkQ, Nat.min_eq_right hkQ']

/-- Every admissible mixture at a tied threshold is allowed, and the
estimate is uniform over all such mixtures.  The input x may represent
the receiving player's own original strategy coordinate. -/
theorem probe_average_error {Q : ℕ} (hQ : 0 < Q) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (z : Fin Q → ℝ)
    (hBR : ∀ n, BinaryBestResponse (z n) (x - ((n.val : ℝ) + 1/2) / Q)) :
    |(∑ n, z n) / Q - x| ≤ 1 / Q := by
  have hQr : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let k := Nat.floor ((Q : ℝ) * x)
  have hklo : (k : ℝ) ≤ (Q : ℝ) * x := Nat.floor_le (mul_nonneg hQr.le hx0)
  have hkhi : (Q : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkQ : k ≤ Q := Nat.floor_le_of_le (by nlinarith)
  have hbelow (n : Fin Q) (hn : n.val < k) : z n = 1 := by
    apply binaryBestResponse_eq_one (hBR n)
    have hn' : (n.val : ℝ) + 1 ≤ k := by exact_mod_cast hn
    have hthreshold : ((n.val : ℝ) + 1/2) / Q < x := by
      apply (div_lt_iff₀ hQr).mpr
      nlinarith
    linarith
  have habove (n : Fin Q) (hn : k < n.val) : z n = 0 := by
    apply binaryBestResponse_eq_zero (hBR n)
    have hn' : (k : ℝ) + 1 ≤ n.val := by exact_mod_cast hn
    have hthreshold : x < ((n.val : ℝ) + 1/2) / Q := by
      apply (lt_div_iff₀ hQr).mpr
      nlinarith
    linarith
  have hsumlo : (k : ℝ) ≤ ∑ n, z n := by
    calc
      (k : ℝ) = ∑ n : Fin Q, if n.val < k then (1 : ℝ) else 0 := by
        rw [sum_fin_cutoff, Nat.min_eq_right hkQ]
      _ ≤ ∑ n, z n := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs with hn
        · rw [hbelow n hn]
        · exact (hBR n).1
  have hsumhi : (∑ n, z n) ≤ (k : ℝ) + 1 := by
    calc
      (∑ n, z n) ≤ ∑ n : Fin Q, if n.val < k + 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs with hn
        · exact (hBR n).2.1
        · have hn' : k < n.val := by omega
          rw [habove n hn']
      _ = (min Q (k+1) : ℕ) := sum_fin_cutoff Q (k+1)
      _ ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.min_le_right Q (k+1)
  have herr : |(∑ n, z n) - (Q : ℝ) * x| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith
  have heq : (∑ n, z n) / Q - x = ((∑ n, z n) - (Q : ℝ)*x) / Q := by
    field_simp
  rw [heq, abs_div, abs_of_pos hQr]
  exact div_le_div_of_nonneg_right herr hQr.le

#print axioms probe_average_error
end KM
