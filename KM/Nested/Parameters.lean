import KM.Nested.ProofTargets

/-! The three choices, with no reference to strategies. -/
noncomputable section
namespace KM.Nested
open Classical

variable {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]

theorem massBoundStatement_proved : MassBoundStatement A := by
  intro N J hJ b hb
  letI : NeZero J := ⟨hJ.ne'⟩
  have hz : 0 ≤ z A N J := by unfold z; positivity
  have hz' : (Fintype.card (Word A N J) : ℝ) * z A N J = 1 :=
    mul_inv_cancel₀ (by positivity)
  have he : R A b N J = ∑ _i : I, ∑ w : Word A N J,
      if Regular b w then z A N J * Lambda b w else 0 := by
    unfold R
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : Regular b w <;> simp [added, hw, Lambda, Finset.mul_sum]
  refine ⟨he, ?_⟩
  rw [he]
  have hpoint (w : Word A N J) :
      (if Regular b w then z A N J * Lambda b w else 0) ≤
      z A N J * (Fintype.card (ActionProfile I A) * (2*b)) := by
    split
    · rename_i hr
      apply mul_le_mul_of_nonneg_left _ hz
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Lambda] using
        Finset.sum_le_sum (s := Finset.univ) (fun c _ => (hr c).2)
    · positivity
  refine (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun w _ => hpoint w).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, risk]
  rw [mul_assoc (Fintype.card I : ℝ) _ (z A N J), hz']
  ring

private theorem err_scale (J m : ℕ) : err A J m = err A 1 m / J := by
  induction m with
  | zero => simp [err]
  | succ m ih =>
    cases m with
    | zero => simp [err]
    | succ m =>
      conv => lhs; rw [err, ih]
      conv => rhs; lhs; rw [err, Nat.cast_one, div_one]
      ring

private theorem choose_resolution (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ J : ℕ, 0 < J ∧ listBound A N J < ρ/2 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 0 (listBound A N 1 / (ρ/2)))
  obtain ⟨hpos,hbound⟩ := max_lt_iff.mp hJ
  refine ⟨J, by exact_mod_cast hpos, ?_⟩
  have he : listBound A N J = listBound A N 1 / J := by
    unfold listBound
    rw [err_scale A J, mul_div_assoc]
  rw [he, div_lt_iff₀ hpos, mul_comm]
  exact (div_lt_iff₀ (by positivity : 0 < ρ/2)).mp hbound

theorem parametersStatement_proved : ParametersStatement A := by
  intro ε ρ hε hρ
  let c := 3 * (Fintype.card I : ℝ) * Fintype.card (ActionProfile I A)
  have hc : 0 < c + 1 := by unfold c; positivity
  let b := min ε (ρ/2) / (c+1)
  have hb : 0 < b := div_pos (lt_min hε (by positivity)) hc
  have he : b * (c+1) = min ε (ρ/2) := div_mul_cancel₀ _ hc.ne'
  refine ⟨b, hb, ?_, ?_⟩
  · rw [← he]
    unfold risk c
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * (Fintype.card I : ℝ)^2 / (b^2 * b))
  have hn : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine ⟨N, by exact_mod_cast hn, ?_, choose_resolution A N hρ⟩
  unfold Concentrated
  rw [div_le_iff₀ (by positivity)]
  exact ((div_lt_iff₀ (by positivity : 0 < b^2*b)).mp hN).le.trans_eq (by ring)

end KM.Nested
