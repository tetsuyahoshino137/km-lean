import KM.V3.ComparisonTargets

noncomputable section

open scoped BigOperators

namespace KM.V3.Comparison

variable {D U : Type} [Fintype D] [Fintype U]

omit [Fintype D] in
private theorem prefix_prefix {J k n m : ℕ} (h : k ≤ n) (h' : n ≤ m) (ξ : History D J m) :
    «prefix» h («prefix» h' ξ) = «prefix» (h.trans h') ξ := rfl

private theorem partialSum_formula {P : Set (Vec D)} {N J : ℕ} (ν : ℝ) (p : Rules P N J)
    {k : ℕ} (hk : k ≤ N) (ξ : History D J k) :
    partialSum ν p hk ξ =
      (N : ℝ)⁻¹ • (∑ i : Fin k, (p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        («prefix» (Nat.le_of_lt i.isLt) ξ) : Vec D)) +
      (ν / Real.sqrt N) • ∑ i : Fin k, gridPoint (ξ i) := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    rw [partialSum, ih, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [smul_add, prefix_prefix, Fin.val_last, Fin.coe_castSucc]
    let past := «prefix» (Nat.le_succ k) ξ
    let u := (N : ℝ)⁻¹ • (∑ i : Fin k, (p ⟨i.val, by omega⟩
      («prefix» (Nat.le_of_lt i.isLt) past) : Vec D))
    let v := (ν / Real.sqrt N) • ∑ i : Fin k, gridPoint (past i)
    let a := (N : ℝ)⁻¹ • (p ⟨k, hk⟩ past : Vec D)
    let b := (ν / Real.sqrt N) • gridPoint (ξ (Fin.last k))
    change (u + v + a + b) = (u + a) + (v + b)
    abel

theorem terminalSumStatement_proved : TerminalSumStatement (D := D) := by
  intro P N J _ _ ν p ξ
  exact partialSum_formula ν p (le_refl N) ξ

theorem response_mono {P : Set (Vec D)} {N J : ℕ} {ν e e' : ℝ}
    {V : Vec D → Vec U} {f : Vec U → P} {p : Rules P N J}
    (h : responseCondition ν V f p e) (hee : e ≤ e') : responseCondition ν V f p e' :=
  ⟨h.1.trans hee, fun k ξ => (h.2 k ξ).trans hee⟩

theorem responses_dist (s : Data D U) {J : ℕ} {e : ℝ} {p q : Rules s.P s.N J}
    (hp : responseCondition s.ν s.V s.f p e) (hq : responseCondition s.ν s.V s.f q e)
    (k : Fin s.N) (ξ ζ : History D J k.val) :
    ‖(p k ξ : Vec D) - (q k ζ : Vec D)‖ ≤ 2 * e + s.Lf *
      ‖conditionalValue s.ν s.V p (Nat.le_of_lt k.isLt) ξ -
        conditionalValue s.ν s.V q (Nat.le_of_lt k.isLt) ζ‖ := by
  let yp := conditionalValue s.ν s.V p (Nat.le_of_lt k.isLt) ξ
  let yq := conditionalValue s.ν s.V q (Nat.le_of_lt k.isLt) ζ
  have hleft := hp.2 k ξ
  have hright := hq.2 k ζ
  calc
    _ ≤ ‖(p k ξ : Vec D) - (s.f yp : Vec D)‖ +
        ‖(s.f yp : Vec D) - (s.f yq : Vec D)‖ +
        ‖(s.f yq : Vec D) - (q k ζ : Vec D)‖ := by
          simpa only [← dist_eq_norm] using
            dist_triangle4 (p k ξ : Vec D) (s.f yp : Vec D) (s.f yq : Vec D) (q k ζ : Vec D)
    _ ≤ _ := by
      rw [norm_sub_rev (s.f yq : Vec D)]
      linarith [s.lipschitz_f yp yq]

/-- Step 3. The same new noise cancels when both rules follow one history. -/
theorem sameHistory_of_conditionalControl (hc : ConditionalControlStatement (D := D) (U := U)) :
    SameHistoryStatement (D := D) (U := U) := by
  intro s hγ k
  induction k with
  | zero =>
    intro hk η hη
    refine ⟨1, zero_lt_one, 1, ?_⟩
    intro J _ _ p q _ _ ξ
    simpa [partialSum] using hη
  | succ k ih =>
    intro hk η hη
    have hk' : k < s.N := hk
    have hN : (0 : ℝ) < s.N := by exact_mod_cast s.N_pos
    have hL : 0 < s.Lf + 1 := by linarith [s.Lf_nonneg]
    let η₁ := η * s.N / (3 * (s.Lf + 1))
    have he₁ : 0 < η₁ := by dsimp [η₁]; positivity
    obtain ⟨δ, hδ, e₁, he₁', J₁, Hc⟩ := hc s hγ k hk'.le η₁ he₁
    obtain ⟨e₂, he₂, J₂, Hf⟩ := ih hk'.le (min δ (η / 3)) (lt_min hδ (by positivity))
    let e := min (min e₁ e₂) ((s.N : ℝ) * η / 6)
    refine ⟨e, lt_min (lt_min he₁' he₂) (by positivity), max J₁ J₂, ?_⟩
    intro J hJ hJpos p q hp hq ξ
    let ζ := «prefix» (Nat.le_succ k) ξ
    have he1 : e ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
    have he2 : e ≤ e₂ := (min_le_left _ _).trans (min_le_right _ _)
    have he3 : e ≤ (s.N : ℝ) * η / 6 := min_le_right _ _
    have hprev := Hf J ((le_max_right ..).trans hJ) hJpos p q
      (response_mono hp he2) (response_mono hq he2) ζ
    have hclose := Hc J ((le_max_left ..).trans hJ) hJpos p q
      (response_mono hp he1) (response_mono hq he1) ζ ζ
      (hprev.trans_le (min_le_left ..))
    have hpq := responses_dist s hp hq ⟨k, hk'⟩ ζ ζ
    have hmul := mul_le_mul_of_nonneg_left hclose.le s.Lf_nonneg
    have htol : s.Lf * η₁ ≤ η * s.N / 3 := by
      dsimp [η₁]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < 3 * (s.Lf + 1))]
      nlinarith [mul_pos hη hN]
    have hscaled : (s.N : ℝ)⁻¹ * ‖(p ⟨k, hk'⟩ ζ : Vec D) - (q ⟨k, hk'⟩ ζ : Vec D)‖ ≤ 2 * η / 3 := by
      rw [← div_eq_inv_mul, div_le_iff₀ hN]
      linarith
    rw [partialSum, partialSum, add_sub_add_right_eq_sub]
    change ‖(partialSum s.ν p hk'.le ζ + _ ) - (partialSum s.ν q hk'.le ζ + _)‖ < η
    rw [add_sub_add_comm, ← smul_sub]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN.le)]
    linarith [hprev.trans_le (min_le_right δ (η / 3))]

/-- End of Lemma A: at time N the common sum of noise terms cancels. -/
theorem comparison_of_sameHistory (h : SameHistoryStatement (D := D) (U := U)) :
    ComparisonStatement (D := D) (U := U) := by
  intro s hγ τ hτ
  obtain ⟨e, he, J₀, H⟩ := h s hγ s.N (le_refl _) τ hτ
  refine ⟨e, he, J₀, ?_⟩
  intro J hJ hJpos p q hp hq ξ
  have hd := H J hJ hJpos p q hp hq ξ
  rw [terminalSumStatement_proved s.P s.N J s.N_pos hJpos s.ν p ξ,
    terminalSumStatement_proved s.P s.N J s.N_pos hJpos s.ν q ξ,
    add_sub_add_right_eq_sub] at hd
  exact hd

end KM.V3.Comparison
