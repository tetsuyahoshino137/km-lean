import KM.FaceChainCoverage

/-! Algebraic comparison of representations along face chains. Supporting
rows will identify the last positive coefficient on an overlap. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

theorem dotProduct_weightedBelief {k l : ℕ} (r : Fin k → ℝ) (w : Fin l → ℝ)
    (v : Fin l → Fin k → ℝ) :
    dotProduct r (weightedBelief w v) = ∑ i, w i * dotProduct r (v i) := by
  simp only [dotProduct, weightedBelief, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem weightedBelief_split_last {k l : ℕ} (w : Fin (l + 1) → ℝ)
    (v : Fin (l + 1) → Fin k → ℝ) :
    weightedBelief w v = weightedBelief (Fin.init w) (Fin.init v) + w (Fin.last l) • v (Fin.last l) := by
  funext c
  simp only [weightedBelief, Fin.sum_univ_castSucc, Fin.init_def, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

theorem chain_point_in_top_weak {m k l : ℕ} (H : PayoffMatrix m k)
    (s : Fin (l + 1) → RowLabel m k → SignType) (b : Fin (l + 1) → Fin k → ℝ)
    (hb : ∀ i, b i ∈ strictSignCell H (s i))
    (hc : ∀ i j, i < j → weakSignCell H (s i) ⊂ weakSignCell H (s j)) (i : Fin (l + 1)) :
    b i ∈ weakSignCell H (s (Fin.last l)) := by
  by_cases heq : i = Fin.last l
  · simpa only [heq] using strictSignCell_subset_weak H (s i) (hb i)
  · exact (hc i (Fin.last l) (lt_of_le_of_ne (Fin.le_last i) heq)).subset
      (strictSignCell_subset_weak H (s i) (hb i))

theorem weighted_sign_of_positive_weight {ι : Type*} [Fintype ι]
    (s : SignType) (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, weakSignConstraint s (x i)) (i : ι) (hi : 0 < w i)
    (hs : SignType.sign (x i) = s) : SignType.sign (∑ j, w j * x j) = s := by
  cases s with
  | zero =>
    have h : (∑ j, w j * x j) = 0 := Finset.sum_eq_zero (fun j _ => by rw [hx j]; simp)
    simp [h]
  | pos =>
    apply sign_pos
    exact (Finset.sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (hx j))).mpr
      ⟨i, Finset.mem_univ i, mul_pos hi (sign_eq_one_iff.mp hs)⟩
  | neg =>
    apply sign_neg
    exact (Finset.sum_neg_iff_of_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (hx j))).mpr
      ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (sign_eq_neg_one_iff.mp hs)⟩

theorem chain_weighted_top_sign {m k l : ℕ} (H : PayoffMatrix m k)
    (s : Fin (l + 1) → RowLabel m k → SignType) (b : Fin (l + 1) → Fin k → ℝ)
    (hb : ∀ i, b i ∈ strictSignCell H (s i))
    (hc : ∀ i j, i < j → weakSignCell H (s i) ⊂ weakSignCell H (s j))
    (w : Fin (l + 1) → ℝ) (hw : ∀ i, 0 ≤ w i) (hpos : 0 < w (Fin.last l))
    (r : RowLabel m k) :
    SignType.sign (dotProduct (evaluatedRow H r) (weightedBelief w b)) = s (Fin.last l) r := by
  rw [dotProduct_weightedBelief]
  exact weighted_sign_of_positive_weight (s (Fin.last l) r) w _ hw
    (fun i => (chain_point_in_top_weak H s b hb hc i).2 r) (Fin.last l) hpos ((hb (Fin.last l)).2 r)

/-- When the last face agrees, its coefficient in the first chain is at
least its coefficient in the second. The reverse application gives equality. -/
theorem chain_last_weight_ge {m k l j : ℕ} (H : PayoffMatrix m k)
    (center : (RowLabel m k → SignType) → Fin k → ℝ)
    (s : Fin (l + 1) → RowLabel m k → SignType) (t : Fin (j + 1) → RowLabel m k → SignType)
    (hs : ∀ i, center (s i) ∈ strictSignCell H (s i))
    (ht : ∀ i, center (t i) ∈ strictSignCell H (t i))
    (hsc : ∀ a b, a < b → weakSignCell H (s a) ⊂ weakSignCell H (s b))
    (htc : ∀ a b, a < b → weakSignCell H (t a) ⊂ weakSignCell H (t b))
    (w : Fin (l + 1) → ℝ) (v : Fin (j + 1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hmass : ∑ i, w i = ∑ i, v i)
    (htop : s (Fin.last l) = t (Fin.last j))
    (heq : weightedBelief w (fun i => center (s i)) = weightedBelief v (fun i => center (t i))) :
    v (Fin.last j) ≤ w (Fin.last l) := by
  cases l with
  | zero =>
    have hsum : (∑ i, w i) = w (Fin.last 0) := by simp
    rw [← hsum, hmass]
    exact Finset.single_le_sum (fun i _ => hv i) (Finset.mem_univ _)
  | succ p =>
    let a : Fin (p + 2) := (Fin.last p).castSucc
    let b : Fin (p + 2) := Fin.last (p + 1)
    obtain ⟨r, hrzero, hrnz⟩ := proper_cell_supporting_row H (s a) (s b)
      ⟨center (s a), hs a⟩ (hsc a b (Fin.castSucc_lt_last _)) (hs b)
    have hprev : ∀ i : Fin (p + 1), dotProduct (evaluatedRow H r) (center (s i.castSucc)) = 0 := by
      intro i
      apply hrzero
      have hle : i.castSucc ≤ a := by change i.val ≤ p; omega
      rcases hle.eq_or_lt with heq | hlt
      · simpa only [heq] using strictSignCell_subset_weak H (s i.castSucc) (hs i.castSucc)
      · exact (hsc i.castSucc a hlt).subset (strictSignCell_subset_weak H (s i.castSucc) (hs i.castSucc))
    have hrow := congrArg (dotProduct (evaluatedRow H r)) heq
    rw [dotProduct_weightedBelief, dotProduct_weightedBelief,
      Fin.sum_univ_castSucc] at hrow
    simp only [hprev, mul_zero, Finset.sum_const_zero, zero_add] at hrow
    rw [Fin.sum_univ_castSucc, ← htop] at hrow
    have hweak : ∀ i : Fin j, weakSignConstraint (s b r)
        (dotProduct (evaluatedRow H r) (center (t i.castSucc))) := by
      intro i
      have h := (chain_point_in_top_weak H t (fun i => center (t i)) ht htc i.castSucc).2 r
      simpa only [← htop] using h
    have hsign := (hs b).2 r
    cases hsr : s b r with
    | zero =>
      exact (hrnz (sign_eq_zero_iff.mp (hsign.trans hsr))).elim
    | pos =>
      have hg : 0 < dotProduct (evaluatedRow H r) (center (s b)) := sign_eq_one_iff.mp (hsign.trans hsr)
      have hsum : 0 ≤ ∑ i : Fin j, v i.castSucc * dotProduct (evaluatedRow H r) (center (t i.castSucc)) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hv i.castSucc) (by simpa only [hsr, weakSignConstraint] using hweak i))
      apply (mul_le_mul_right hg).mp
      change v (Fin.last j) * dotProduct (evaluatedRow H r) (center (s b)) ≤
        w b * dotProduct (evaluatedRow H r) (center (s b))
      linarith
    | neg =>
      have hg : dotProduct (evaluatedRow H r) (center (s b)) < 0 := sign_eq_neg_one_iff.mp (hsign.trans hsr)
      have hsum : (∑ i : Fin j, v i.castSucc * dotProduct (evaluatedRow H r) (center (t i.castSucc))) ≤ 0 :=
        Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hv i.castSucc)
          (by simpa only [hsr, weakSignConstraint] using hweak i))
      apply (mul_le_mul_right_of_neg hg).mp
      change w b * dotProduct (evaluatedRow H r) (center (s b)) ≤
        v (Fin.last j) * dotProduct (evaluatedRow H r) (center (s b))
      linarith

#print axioms chain_last_weight_ge

end KM.Geometry
