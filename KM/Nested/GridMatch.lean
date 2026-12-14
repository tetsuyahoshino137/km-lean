import KM.Nested.ComparisonTargets

/-!
# Card translations and their boundary

The cyclic translation in one coordinate follows the finite-grid argument
in the earlier Overlap module. Here we keep the exact integer displacement
and prove the strict residual bound. The same counting lemma applies to
both the boundary of the grid and a single near-tie strip.
-/

noncomputable section
open Finset Classical
namespace KM.Nested

private theorem translateRight (J : ℕ) (hJ : 0 < J) (s : ℕ) :
    ∃ (r : Equiv.Perm (Fin J)) (B : Finset (Fin J)), B.card ≤ s ∧
      ∀ j ∉ B, (r j).val = j.val + s := by
  by_cases hs : J ≤ s
  · exact ⟨Equiv.refl _, univ, by simpa using hs, by simp⟩
  let a : Fin J := ⟨s, by omega⟩
  let last : Fin J := ⟨J-1-s, by omega⟩
  letI : NeZero J := ⟨hJ.ne'⟩
  refine ⟨Equiv.addRight a, Ioi last, ?_, ?_⟩
  · rw [Fin.card_Ioi]
    dsimp [last]
    omega
  intro j hj
  have hj' : j ≤ last := by simpa using hj
  have hj'' : j.val ≤ J-1-s := hj'
  change (j+a).val = j.val + a.val
  rw [Fin.val_add, Nat.mod_eq_of_lt (show j.val+a.val < J by dsimp [a]; omega)]

theorem shiftStatement_proved : ShiftStatement := by
  intro J hJ h _ δ
  obtain ⟨r, B, hb, hr⟩ := translateRight J hJ ⌊|δ| / h⌋₊
  by_cases hδ : 0 ≤ δ
  · refine ⟨r.symm, B.map r.toEmbedding, by simpa using hb, ?_⟩
    intro j hj
    have hpre : r.symm j ∉ B := fun he =>
      hj (mem_map.mpr ⟨r.symm j, he, r.apply_symm_apply j⟩)
    have hval := hr _ hpre
    rw [r.apply_symm_apply] at hval
    have hr' := congrArg Nat.cast (α := ℕ) (β := ℝ) hval
    rw [Nat.cast_add] at hr'
    rw [offset, if_pos hδ]
    linarith
  · refine ⟨r, B, hb, fun j hj => ?_⟩
    rw [offset, if_neg hδ, hr j hj, Nat.cast_add]

private theorem residual {δ h : ℝ} (hh : 0 < h) : |δ + h * offset δ h| < h := by
  have lo := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (abs_nonneg δ) hh.le))
  have hi := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (|δ| / h))
  unfold offset
  split_ifs with hδ
  · rw [abs_of_nonneg hδ] at lo hi ⊢
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [abs_of_neg (lt_of_not_ge hδ)] at lo hi ⊢
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Fixing the other entries and counting at most m choices for one
entry gives a fraction at most m/J in the full deck. -/
theorem cardFractionAt {D : Type} [Fintype D] {J : ℕ} (hJ : 0 < J)
    (c : D) (S : Finset (D → Fin J)) (m : ℕ)
    (h : ∀ w : {i : D // i ≠ c} → Fin J,
      (univ.filter (fun j : Fin J => (Equiv.piSplitAt c (fun _ => Fin J)).symm (j,w) ∈ S)).card ≤ m) :
    (S.card : ℝ) / Fintype.card (D → Fin J) ≤ (m : ℝ) / J := by
  letI : NeZero J := ⟨hJ.ne'⟩
  let W := {i : D // i ≠ c} → Fin J
  let e := Equiv.piSplitAt c (fun _ => Fin J)
  let f := fun u : D → Fin J => if u ∈ S then 1 else 0
  have hc : S.card ≤ Fintype.card W * m := calc
    S.card = ∑ u, f u := by simp [f]
    _ = ∑ a : Fin J × W, f (e.symm a) := (e.symm.sum_comp f).symm
    _ = ∑ w : W, ∑ j : Fin J, f (e.symm (j,w)) := by rw [Fintype.sum_prod_type, sum_comm]
    _ ≤ ∑ _ : W, m := by
      apply sum_le_sum
      intro w _
      simpa only [card_filter] using h w
    _ = _ := by simp
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq
  rw [Nat.cast_mul]
  field_simp
  exact mul_comm _ _

/-- Union bound with one common denominator, also for overlapping sets. -/
theorem cardFractionUnion {D U : Type} [Fintype U] [DecidableEq U] (s : Finset D) (t : D → Finset U) :
    ((s.biUnion t).card : ℝ) / Fintype.card U ≤
      ∑ c ∈ s, ((t c).card : ℝ) / Fintype.card U := by
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (card_biUnion_le (s := s) (t := t))

theorem gridMatchStatement_proved (D : Type) [Fintype D] : GridMatchStatement D := by
  intro J hJ h hh δ
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  choose r B hb hr using fun c => shiftStatement_proved J hJ h hh (δ c)
  let R : Equiv.Perm (D → Fin J) := Equiv.piCongrRight r
  let bad (c : D) := univ.filter (fun u : D → Fin J => u c ∈ B c)
  refine ⟨R, univ.biUnion bad, ?_, ?_⟩
  · apply (cardFractionUnion univ bad).trans
    rw [sum_div]
    apply sum_le_sum
    intro c _
    have hfrac : ((bad c).card : ℝ) / Fintype.card (D → Fin J) ≤ ((B c).card : ℝ) / J := by
      apply cardFractionAt hJ c
      intro w
      simp [bad, Equiv.piSplitAt_symm_apply]
    apply hfrac.trans
    rw [mul_comm (J : ℝ) h, ← div_div]
    apply div_le_div_of_nonneg_right _ hj.le
    exact (Nat.cast_le.mpr (hb c)).trans (Nat.floor_le (by positivity))
  intro u hu c
  have hgood : u c ∉ B c := fun hbad =>
    hu (mem_biUnion.mpr ⟨c, mem_univ c, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩)
  change |δ c + h * ((((r c) (u c)).val : ℝ) - (u c).val)| < h
  rw [hr c _ hgood, add_sub_cancel_left]
  exact residual hh

end KM.Nested
