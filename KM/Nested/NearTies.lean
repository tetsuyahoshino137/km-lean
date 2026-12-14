import KM.Nested.GridMatch

/-!
# Last-card estimates

The extreme-index argument and the reduction to unordered pairs adapt
general observations from the earlier AverageResponse module. Here the
slope is chosen afresh for each pair from its two payoff rows. Individual
coordinates may have slope zero.
-/

noncomputable section
open Finset Classical
namespace KM.Nested

theorem sliceStatement_proved : SliceStatement := by
  intro J d x v hv
  let S := univ.filter (fun j : Fin J => |x + v * j.val| ≤ d * |v|)
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    let b := S.max' hs
    have ha := abs_le.mp (mem_filter.mp (S.min'_mem hs)).2
    have hb := abs_le.mp (mem_filter.mp (S.max'_mem hs)).2
    have hspan : (b.val : ℝ) - a.val ≤ 2 * d := by
      apply le_trans (le_abs_self _)
      apply le_of_mul_le_mul_left _ (abs_pos.mpr hv)
      rw [← abs_mul]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hs' : b.val ≤ 2*d + a.val := by exact_mod_cast (sub_le_iff_le_add.mp hspan)
    have hc := card_le_card (show S ⊆ Icc a b from
      fun j hj => mem_Icc.mpr ⟨S.min'_le j hj, S.le_max' j hj⟩)
    rw [Fin.card_Icc] at hc
    change S.card ≤ 2*d + 1
    omega
  · change S.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hs]

/-- The varying coordinate contributes a signed affine term. The absolute
value of its slope is exactly the normalizing factor. -/
theorem stripStatement_proved (D : Type) [Fintype D] : StripStatement D := by
  intro J hJ y Δ M h hM hh hc
  obtain ⟨c, hc⟩ := hc
  have hv : |h * Δ c| = M * h := by rw [abs_mul, abs_of_pos hh, hc, mul_comm]
  have hne : h * Δ c ≠ 0 := abs_pos.mp (hv.symm ▸ mul_pos hM hh)
  apply (cardFractionAt hJ c (strip D J y Δ M h) (2*Fintype.card D+1) ?_).trans_eq
  · push_cast
    rfl
  intro w
  letI : NeZero J := ⟨hJ.ne'⟩
  let u := fun j : Fin J => (Equiv.piSplitAt c (fun _ => Fin J)).symm (j, w)
  let x := (∑ d ∈ univ.erase c, (y d + h * (u 0 d).val) * Δ d) + y c * Δ c
  have haff (j : Fin J) :
      (∑ d, (y d + h * (u j d).val) * Δ d) = x + h * Δ c * j.val := by
    rw [← sum_erase_add _ _ (mem_univ c)]
    have he : (∑ d ∈ univ.erase c, (y d + h * (u j d).val) * Δ d) =
        ∑ d ∈ univ.erase c, (y d + h * (u 0 d).val) * Δ d := by
      apply sum_congr rfl
      intro d hd
      simp [u, Equiv.piSplitAt_symm_apply, (mem_erase.mp hd).1]
    rw [he, show u j c = j by simp [u, Equiv.piSplitAt_symm_apply]]
    dsimp only [x]
    ring
  apply le_trans _ (sliceStatement_proved J (Fintype.card D) x (h*Δ c) hne)
  apply card_le_card
  intro j hj
  have hm : u j ∈ strip D J y Δ M h := (mem_filter.mp hj).2
  have hsum := (mem_filter.mp hm).2
  exact mem_filter.mpr ⟨mem_univ _, by rw [hv, ← mul_assoc, ← haff]; exact hsum⟩

private theorem positive_atom {B : Type} [Fintype B] {p : B → ℝ} (hp : IsProbability p) :
    ∃ a, 0 < p a := by
  by_contra! hn
  have hz (a : B) : p a = 0 := (hn a).antisymm (hp.1 a)
  simpa [hz] using hp.2

private theorem point_of_only {B : Type} [Fintype B] {p : B → ℝ} (hp : IsProbability p)
    (a : B) (ha : ∀ x, 0 < p x → x = a) (x : B) :
    p x = if x = a then 1 else 0 := by
  have he (y : B) (hy : y ≠ a) : p y = 0 :=
    (le_of_not_gt fun hpos => hy (ha _ hpos)).antisymm (hp.1 y)
  split_ifs with h
  · subst x
    exact (sum_eq_single_of_mem a (mem_univ _) (fun y _ hy => he y hy)).symm.trans hp.2
  · exact he _ h

theorem supportStatement_proved (B : Type) [Fintype B] : SupportStatement B := by
  intro p q hp hq hne
  by_contra! h
  obtain ⟨a, ha⟩ := positive_atom hp
  obtain ⟨z, hz⟩ := positive_atom hq
  have he := h a z ha hz
  subst z
  exact hne (funext fun x =>
    (point_of_only hp a (fun y hy => h y a hy hz) x).trans
    (point_of_only hq a (fun y hy => (h a y ha hy).symm) x).symm)

theorem tieStatement_proved (D B : Type) [Fintype D] [Nonempty D] : TieStatement D B := by
  intro G x x' h hclose a z hx hx'
  unfold Near
  rw [abs_of_nonneg hx]
  calc
    _ ≤ (∑ c, x c * rowDiff G a z c) - ∑ c, x' c * rowDiff G a z c := by linarith only [hx']
    _ = ∑ c, (x c - x' c) * rowDiff G a z c := by simp_rw [sub_mul, sum_sub_distrib]
    _ ≤ ∑ _ : D, h * rowMax G a z := by
      apply sum_le_sum
      intro c _
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (hclose c).le
        (le_sup' (fun d => |rowDiff G a z d|) (mem_univ c))
        (abs_nonneg _) ((abs_nonneg _).trans (hclose c).le)
    _ = _ := by simp; ring

private theorem near_flip {D B : Type} [Fintype D] [Nonempty D] (G : B → D → ℝ)
    (x : D → ℝ) (h : ℝ) (a z : B) (he : Near G x h z a) : Near G x h a z := by
  have hm : rowMax G a z = rowMax G z a := by
    exact sup'_congr univ_nonempty rfl (fun c _ => abs_sub_comm _ _)
  have hd (c : D) : rowDiff G a z c = -rowDiff G z a c := by simp [rowDiff]
  unfold Near at he ⊢
  rw [hm]
  simpa only [hd, mul_neg, sum_neg_distrib, abs_neg] using he

/-- Reduce to one unordered pair before choosing its largest entry. -/
theorem nearCountStatement_proved (D B : Type) [Fintype D] [Nonempty D] [Fintype B] :
    NearCountStatement D B := by
  intro G hG J hJ y h hh
  let pairs := (univ : Finset B).powersetCard 2
  let band (p : Finset B) := univ.filter (fun u : D → Fin J =>
    ∃ a ∈ p, ∃ z ∈ p, a ≠ z ∧ Near G (fun c => y c + h * (u c).val) h a z)
  have hcover : nearCards G J y h ⊆ pairs.biUnion band := by
    intro u hu
    obtain ⟨a,z,haz,H⟩ := (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨{a,z}, mem_powersetCard.mpr ⟨subset_univ _, by simp [haz]⟩,
      mem_filter.mpr ⟨mem_univ _, a, by simp, z, by simp, haz, H⟩⟩
  have hband (p : Finset B) (hp : p ∈ pairs) :
      ((band p).card : ℝ) / Fintype.card (D → Fin J) ≤ (2 * (Fintype.card D : ℝ)+1) / J := by
    obtain ⟨a,z,haz,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    have hsub : band {a,z} ⊆ strip D J y (rowDiff G a z) (rowMax G a z) h := by
      intro u hu
      obtain ⟨x,hx,v,hv,hxv,H⟩ := (mem_filter.mp hu).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at hx hv
      rcases hx with rfl | rfl <;> rcases hv with rfl | rfl
      all_goals first | contradiction | exact H | exact near_flip G _ h _ _ H
    obtain ⟨c, hc⟩ := hG a z haz
    have hM : 0 < rowMax G a z :=
      lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hc))
        (le_sup' (fun d => |rowDiff G a z d|) (mem_univ c))
    obtain ⟨d, _, hd⟩ := exists_mem_eq_sup' univ_nonempty (fun d => |rowDiff G a z d|)
    apply le_trans _ (stripStatement_proved D J hJ y _ _ h hM hh ⟨d, hd.symm⟩)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hcover)) (by positivity)).trans
  apply (cardFractionUnion pairs band).trans
  apply (sum_le_sum hband).trans_eq
  simp only [sum_const, nsmul_eq_mul, pairs, card_powersetCard, card_univ]
  ring

end KM.Nested
