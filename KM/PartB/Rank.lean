import KM.PartB.RankTargets
import KM.PartB.Grid

/-! The signal match and the comparison of payoff rankings in app:b_comparison. -/
noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

theorem pairCountStatement_proved : PairCountStatement (A := A) := by
  unfold PairCountStatement ActionPair pairCount
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    (Sym2.card_subtype_not_diag (α := A i)).trans (Nat.choose_two_right _)

private lemma rank_width_pos (hI : 2 ≤ Fintype.card I) : 0 < widthB I := by
  have hi : 0 < Fintype.card I := by omega
  unfold widthB
  positivity

private lemma rank_mesh_pos (hI : 2 ≤ Fintype.card I) (J : ℕ) [NeZero J] :
    0 < mesh (widthB I) J :=
  div_pos (rank_width_pos hI) (Nat.cast_pos.mpr (NeZero.pos J))

theorem differenceStatement_proved : DifferenceStatement (A := A) := by
  intro b H J σ τ k s t z u c
  rw [x_extend, x_extend, diffB]
  ring

theorem matchingDistanceStatement_proved : MatchingDistanceStatement (A := A) := by
  intro H J _ σ τ k s t hk
  have hp := product_tv_bound (Q σ s) (Q τ t) (Q_prob σ s hk) (Q_prob τ t hk)
    _ (tv_le_pDist _ _)
  unfold tv at hp
  unfold diffB
  linarith only [hp]

theorem matchingShiftStatement_proved : MatchingShiftStatement (A := A) := by
  intro hI b H J _ σ τ k s t _ r hr z hz c
  let m := moveB σ τ s t
  have hround : |diffB σ τ s t c - (m c : ℝ) * mesh (widthB I) J| < mesh (widthB I) J :=
    (round_steps _ _ (rank_mesh_pos hI J)).2
  rw [differenceStatement_proved b H J σ τ s t, gridB, gridB, grid_shift (widthB I) m hz c]
  calc
    _ = |(X b σ s c - X b τ t c) + (diffB σ τ s t c - (m c : ℝ) * mesh (widthB I) J)| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hr c) hround.le)

/-- The coordinate count in the proof of lem:b_matching_iii. In contrast with
a common bound on each coordinate, keep the individual losses in the sum. -/
private lemma rank_loss_sum {D : Type} [Fintype D] {J : ℕ} [NeZero J]
    (m : D → ℤ) : loss J m ≤ ∑ c, ((m c).natAbs : ℝ) / J := by
  let bad (c : D) := Finset.univ.filter fun z : D → Fin J =>
    ¬ (0 ≤ (z c).val + m c ∧ (z c).val + m c < (J : ℤ))
  have hsub : (matched J m)ᶜ ⊆ Finset.univ.biUnion bad := by
    intro z hz
    simp only [Finset.mem_compl, matched, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall] at hz
    obtain ⟨c, hc⟩ := hz
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [loss_eq]
  calc
    _ ≤ (↑(∑ c, (bad c).card) : ℝ) / Fintype.card (D → Fin J) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
    _ = ∑ c, ((bad c).card : ℝ) / Fintype.card (D → Fin J) := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      apply coordinate_fraction c
      intro u hu v hv _
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have := (u c).isLt
      have := (v c).isLt
      omega

theorem matchingLossStatement_proved : MatchingLossStatement (A := A) := by
  intro hI H J _ σ τ k s t hk
  have hw := rank_width_pos hI
  have hh := rank_mesh_pos hI J
  refine ⟨(rank_loss_sum (moveB σ τ s t)).trans ?_, ?_, ?_⟩
  · rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro c _
    rw [displacementB, abs_mul, abs_of_pos hh, Int.cast_natAbs, Int.cast_abs, mesh]
    exact le_of_eq (by field_simp)
  · apply div_le_div_of_nonneg_right _ hw.le
    apply Finset.sum_le_sum
    intro c _
    rw [displacementB, abs_mul, abs_of_pos hh]
    exact (round_steps _ _ hh).1
  · rw [div_le_iff₀ hw]
    exact (matchingDistanceStatement_proved H J σ τ s t hk).trans (by
      unfold widthB
      exact le_of_eq (by ring))

theorem averagingBStatement_proved {Y : Type} [Fintype Y] :
    AveragingBStatement (A := A) (Y := Y) := by
  intro J _ m f g hf hg
  exact averaging_enumeration J m f g hf hg (inferInstance : Fintype (SigB A J))

/-- A coordinate attaining the supremum exists, even without assuming that
the index type is inhabited separately: the nonzero vector guarantees this. -/
private lemma rank_peak {D : Type} [Fintype D] (v : D → ℝ) (hv : v ≠ 0) :
    ∃ c, |v c| = ‖v‖ := by
  by_contra! hall
  have hlt : ‖v‖ < ‖v‖ := by
    apply (pi_norm_lt_iff (norm_pos_iff.mpr hv)).mpr
    intro c
    exact lt_of_le_of_ne (norm_le_pi_norm v c) (by rw [Real.norm_eq_abs]; exact hall c)
  exact lt_irrefl _ hlt

/-- On a fiber where all coordinates other than c agree, the difference
of the two linear forms consists of the c term only. -/
private lemma rank_fiber {J : ℕ} (b : ℝ) (D x : ActionProfile I A → ℝ)
    (c : ActionProfile I A) (u v : SigB A J) (he : ∀ e, e ≠ c → u e = v e) :
    (∑ e, D e * (x e + gridB I b (v e))) - (∑ e, D e * (x e + gridB I b (u e))) =
      D c * (gridB I b (v c) - gridB I b (u c)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · ring
  · intro e _ hne
    rw [he e hne, sub_self]

/-- With the other coordinates fixed, the near-tie condition is exactly
membership in a closed interval of radius dNh. The intercept y is computed
once from a reference signal u and is independent of the varying coordinate. -/
private lemma rank_interval {J : ℕ} (b : ℝ) (N : ℕ) (D x : ActionProfile I A → ℝ)
    (c : ActionProfile I A) (hc : |D c| = ‖D‖) (hD : D ≠ 0) (u : SigB A J) :
    ∃ y : ℝ, ∀ v : SigB A J, (∀ e, e ≠ c → u e = v e) →
      (v ∈ nearB b N J D x ↔
        |gridB I b (v c) + y / D c| ≤ (dimB A : ℝ) * N * mesh (widthB I) J) := by
  let y := (∑ e, D e * (x e + gridB I b (u e))) - D c * gridB I b (u c)
  refine ⟨y, ?_⟩
  intro v he
  have hpos : 0 < |D c| := hc.symm ▸ norm_pos_iff.mpr hD
  have hne := abs_pos.mp hpos
  have hlin : (∑ e, D e * (x e + gridB I b (v e))) =
      (gridB I b (v c) + y / D c) * D c := by
    rw [add_mul, div_mul_cancel₀ _ hne]
    unfold y
    linarith only [rank_fiber b D x c u v he]
  rw [nearB, Finset.mem_filter, and_iff_right (Finset.mem_univ v), hlin, abs_mul, ← hc]
  exact mul_le_mul_iff_left₀ hpos

theorem nearTieStatement_proved : NearTieStatement (A := A) := by
  intro hI b N J _ D hD x
  obtain ⟨c, hc⟩ := rank_peak D hD
  rw [mul_comm (2 * dimB A * N + 1), mul_assoc 2]
  apply coordinate_count c
  intro u hu v hv he
  obtain ⟨y, hy⟩ := rank_interval b N D x c hc hD u
  have lo := (abs_le.mp ((hy u (fun _ _ => rfl)).mp hu)).1
  have hi := (abs_le.mp ((hy v he).mp hv)).2
  apply grid_span (rank_mesh_pos hI J) b
  rw [Nat.cast_mul]
  unfold gridB at lo hi
  linarith only [lo, hi]

/-- D for a given player and two actions. Reversing them reverses the sign. -/
private def rowDiff (g : BaseGame I A) (i : I) (a a' : A i) (c : ActionProfile I A) : ℝ :=
  g i (Function.update c i a) - g i (Function.update c i a')

omit [Fintype I] [∀ i, Fintype (A i)] in
private lemma row_ne_zero (g : BaseGame I A) (hg : g ∉ V3.exceptionalGames)
    (i : I) (a a' : A i) (ha : a ≠ a') : rowDiff g i a a' ≠ 0 := by
  intro he
  exact hg ⟨i, a, a', ha, fun p => sub_eq_zero.mp (congrFun he p)⟩

private lemma G_gap (g : BaseGame I A) (i : I) (a a' : A i) (x : ActionProfile I A → ℝ) :
    G g i a x - G g i a' x = ∑ c, rowDiff g i a a' c * x c := by
  rw [G, G, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by unfold rowDiff; ring

private lemma rank_change (D x y : ActionProfile I A → ℝ) (r : ℝ)
    (hxy : ∀ c, |x c - y c| ≤ r) :
    |(∑ c, D c * x c) - (∑ c, D c * y c)| ≤ (dimB A : ℝ) * r * ‖D‖ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, |D c * x c - D c * y c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : ActionProfile I A, ‖D‖ * r := by
      apply Finset.sum_le_sum
      intro c _
      rw [← mul_sub, abs_mul]
      have hd : |D c| ≤ ‖D‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm D c
      exact mul_le_mul hd (hxy c) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dimB]; ring

/-- All pairs are compared using one orientation of each unordered pair. -/
private def pairRow (g : BaseGame I A) (q : ActionPair A) :=
  rowDiff g q.1 q.2.1.out.1 q.2.1.out.2

omit [Fintype I] [∀ i, Fintype (A i)] in
private lemma pairRow_ne (g : BaseGame I A) (hg : g ∉ V3.exceptionalGames) (q : ActionPair A) :
    pairRow g q ≠ 0 := by
  apply row_ne_zero g hg
  intro he
  apply q.2.2
  have hd := (Sym2.isDiag_iff_proj_eq _).mpr he
  rw [Sym2.mk, Quot.out_eq] at hd
  exact hd

private lemma rank_reversed (b : ℝ) (N J : ℕ) (x : ActionProfile I A → ℝ)
    (g : BaseGame I A) (i : I) (a a' : A i) :
    nearB b N J (rowDiff g i a' a) x = nearB b N J (rowDiff g i a a') x := by
  have hn : rowDiff g i a' a = -rowDiff g i a a' := by
    funext c
    simp only [rowDiff, Pi.neg_apply, neg_sub]
  simp only [hn, nearB, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, abs_neg, norm_neg]

private lemma pairRow_near (b : ℝ) (N J : ℕ) (x : ActionProfile I A → ℝ)
    (g : BaseGame I A) (i : I) (a a' : A i) (ha : a ≠ a') :
    ∃ q : ActionPair A, nearB b N J (pairRow g q) x = nearB b N J (rowDiff g i a a') x := by
  let p := Sym2.mk (a,a')
  refine ⟨⟨i, p, mt Sym2.mk_isDiag_iff.mp ha⟩, ?_⟩
  change nearB b N J (rowDiff g i p.out.1 p.out.2) x = _
  rcases Sym2.rel_iff'.mp (Sym2.exact (show Sym2.mk p.out = Sym2.mk (a,a') from p.out_eq)) with h|h
  · rw [h]
  · rw [h]
    exact rank_reversed b N J x g i a a'

private lemma rank_total (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (g : BaseGame I A) (hg : g ∉ V3.exceptionalGames) (b : ℝ) (N J : ℕ) [NeZero J]
    (x : ActionProfile I A → ℝ) :
    ((Finset.univ.biUnion (fun q => nearB b N J (pairRow g q) x)).card : ℝ) ≤
      alphaB A N J * Fintype.card (SigB A J) := by
  have hcard : (Finset.univ.biUnion (fun q => nearB b N J (pairRow g q) x)).card ≤
      pairCount A * ((2 * dimB A * N + 1) * J ^ (dimB A - 1)) := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _q : ActionPair A, (2 * dimB A * N + 1) * J ^ (dimB A - 1) :=
        Finset.sum_le_sum fun q _ =>
          nearTieStatement_proved hI b N J _ (pairRow_ne g hg q) x
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pairCountStatement_proved]
  haveI : ∀ i, Nonempty (A i) := fun i =>
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) (hA i))
  have hd : 0 < dimB A := Fintype.card_pos
  have hj : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  apply (Nat.cast_le.mpr hcard).trans
  have hs := (signalStatement_proved A J b (by omega) (NeZero.pos J)).2.2.2.2
  have hpow : (J : ℝ) ^ dimB A = (J : ℝ) ^ (dimB A - 1) * J := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [alphaB, hs]
  push_cast
  rw [hpow]
  exact le_of_eq (by field_simp)

/-- Away from the near tie, if the first vector weakly favors a, both vectors
strictly favor a. This applies in either direction to any pair of distinct actions. -/
private lemma rank_strict (g : BaseGame I A) (i : I) (a a' : A i)
    (x y : ActionProfile I A → ℝ) (r : ℝ) (hxy : ∀ c, |x c - y c| ≤ r)
    (hgap : (dimB A : ℝ) * r * ‖rowDiff g i a a'‖ < |G g i a x - G g i a' x|)
    (hmax : G g i a' x ≤ G g i a x) :
    G g i a' x < G g i a x ∧ G g i a' y < G g i a y := by
  have h := rank_change (rowDiff g i a a') x y r hxy
  rw [← G_gap, ← G_gap] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hmax)] at hgap
  have hlt := h.trans_lt hgap
  exact ⟨sub_pos.mp (lt_of_le_of_lt (abs_nonneg _) hlt),
    sub_pos.mp (by linarith only [(le_abs_self _).trans_lt hlt])⟩

theorem rankingStatement_proved : RankingStatement (A := A) := by
  intro hI hA g hg b H J _ σ τ s t hc m
  let x := fun c => X b σ s c + jointLaw (Q σ s) c
  let allBad := Finset.univ.biUnion (fun q => nearB b (H+1) J (pairRow g q) x)
  let bad := matched J m ∩ allBad
  have hbad : bad.card ≤ allBad.card := Finset.card_le_card Finset.inter_subset_right
  refine ⟨bad, Finset.inter_subset_left,
    (Nat.cast_le.mpr hbad).trans (rank_total hI hA g hg b (H+1) J x), ?_⟩
  intro z hz hgood i
  have hxy : ∀ c, |X b σ (extend s z) c - X b τ (extend t (shift m z)) c| ≤
      ((H+1 : ℕ) : ℝ) * mesh (widthB I) J := by
    intro c
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact matchingShiftStatement_proved hI b H J σ τ s t le_rfl _ hc z hz c
  -- For any two distinct actions, orient the pair by its weak ranking
  -- at the first vector. Both rankings are then strict in this direction.
  have same (a a' : A i) (ha' : a' ≠ a)
      (hle : G g i a' (X b σ (extend s z)) ≤ G g i a (X b σ (extend s z))) :
      G g i a' (X b σ (extend s z)) < G g i a (X b σ (extend s z)) ∧
      G g i a' (X b τ (extend t (shift m z))) < G g i a (X b τ (extend t (shift m z))) := by
    apply rank_strict g i a a' _ _ _ hxy _ hle
    rw [G_gap, ← mul_assoc (dimB A : ℝ)]
    by_contra! hnear
    apply hgood
    obtain ⟨q, hq⟩ := pairRow_near b (H+1) J x g i a a' ha'.symm
    refine Finset.mem_inter.mpr ⟨hz, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, ?_⟩⟩
    rw [hq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa only [x_extend, x] using hnear
  haveI : Nonempty (A i) := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) (hA i))
  obtain ⟨a, ha⟩ := Finite.exists_max (fun a => G g i a (X b σ (extend s z)))
  exact ⟨a, fun a' hne => same a a' hne (ha a')⟩

end KM.PartB
