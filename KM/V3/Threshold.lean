import KM.V3.GeometryTargets

noncomputable section
namespace KM.V3.Geometry

open Set MeasureTheory
open scoped BigOperators
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)]

theorem index_iff (b : ℝ) (w : Coord A → ℝ) (j : I) (r : ℝ) (n : ℕ) :
    thresholdIndex b w j r ≤ n ↔
      Fintype.card (A j) - 1 ≤ n ∨ ∃ l : Cut A j, l.val ≤ n ∧ r ≤ theta b w j l := by
  classical
  simp only [thresholdIndex]
  split_ifs with hh
  · set hits := Finset.univ.filter fun l : Cut A j => r ≤ theta b w j l
    have hm : hits.min' hh ∈ hits := hits.min'_mem hh
    have ht : r ≤ theta b w j (hits.min' hh) := (Finset.mem_filter.mp hm).2
    constructor
    · intro h; exact Or.inr ⟨_, h, ht⟩
    · rintro (h | ⟨l,hl,h⟩)
      · exact (hits.min' hh).isLt.le.trans h
      · exact (show (hits.min' hh).val ≤ l.val from hits.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).trans hl
  · constructor
    · exact Or.inl
    · rintro (h | ⟨l,hl,h⟩)
      · exact h
      · exact False.elim (hh ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

private theorem measurable_index_le (b : ℝ) (w : Coord A → ℝ) (j : I) (n : ℕ) :
    MeasurableSet {r : ℝ | thresholdIndex b w j r ≤ n} := by
  simp_rw [index_iff]
  apply MeasurableSet.union (MeasurableSet.const _)
  change MeasurableSet {r : ℝ | ∃ l : Cut A j, l.val ≤ n ∧ r ≤ theta b w j l}
  simp only [setOf_exists]
  exact MeasurableSet.iUnion fun l : Cut A j => (MeasurableSet.const _).inter measurableSet_Iic

def fiber (b : ℝ) (w : Coord A → ℝ) (j : I) (a : A j) : Set ℝ :=
  {r | r ∈ Icc 0 1 ∧ thresholdIndex b w j r = (enum j a).val}

theorem measurable_fiber (b : ℝ) (w : Coord A → ℝ) (j : I) (a : A j) :
    MeasurableSet (fiber b w j a) := by
  have heq (n : ℕ) : MeasurableSet {r | thresholdIndex b w j r = n} := by
    cases n with
    | zero => simpa using measurable_index_le b w j 0
    | succ n =>
      convert (measurable_index_le b w j (n+1)).diff (measurable_index_le b w j n) using 1
      ext r
      change _ = n + 1 ↔ _ ≤ n+1 ∧ ¬ _ ≤ n
      omega
  exact measurableSet_Icc.inter (heq _)

theorem sum_fibers (b : ℝ) (w : Coord A → ℝ) (j : I) (s : Finset (A j)) :
    (∑ a ∈ s, phi b w j a) = volume.real (⋃ a ∈ s, fiber b w j a) := by
  classical
  apply Eq.symm
  apply measureReal_biUnion_finset
  · intro a _ a' _ haa
    apply disjoint_left.mpr
    intro r hr hr'
    apply haa
    exact (enum j).injective (Fin.ext (hr.2.symm.trans hr'.2))
  · intro a _; exact measurable_fiber _ _ _ _
  · intro a _
    exact measure_ne_top_of_subset (fun _ h => h.1) (measure_Icc_lt_top (μ := volume) (a := (0 : ℝ)) (b := 1)).ne

theorem index_lt (b : ℝ) (w : Coord A → ℝ) (j : I) (r : ℝ) (hcard : 0 < Fintype.card (A j)) :
    thresholdIndex b w j r < Fintype.card (A j) := by
  have h := (index_iff b w j r (Fintype.card (A j) - 1)).2 (Or.inl le_rfl)
  omega

theorem phi_probability (b : ℝ) (w : Coord A → ℝ) (j : I) (hcard : 0 < Fintype.card (A j)) :
    IsProbability (phi b w j) := by
  refine ⟨fun a => ENNReal.toReal_nonneg, ?_⟩
  rw [sum_fibers]
  have h : (⋃ a ∈ (Finset.univ : Finset (A j)), fiber b w j a) = Icc 0 1 := by
    ext r
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    constructor
    · rintro ⟨a,ha⟩; exact ha.1
    · intro hr
      refine ⟨(enum j).symm ⟨_,index_lt b w j r hcard⟩, hr, ?_⟩
      simp
  rw [h]
  norm_num [measureReal_def, Real.volume_Icc]

theorem phi_cumulative (b : ℝ) (w : Coord A → ℝ) (j : I)
    (hbounds : ∀ l, theta b w j l ∈ Icc 0 1) (hmono : Monotone (theta b w j)) (l : Cut A j) :
    cum j (phi b w j) l = theta b w j l := by
  classical
  let s := Finset.univ.filter (first j l)
  change (∑ a, if first j l a then phi b w j a else 0) = _
  rw [← Finset.sum_filter, sum_fibers]
  have hset : (⋃ a ∈ s, fiber b w j a) = Icc 0 (theta b w j l) := by
    ext r
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, s, exists_prop]
    constructor
    · rintro ⟨a,hfirst,hr⟩
      have hi : thresholdIndex b w j r ≤ l.val := hr.2 ▸ hfirst
      rcases (index_iff b w j r l.val).1 hi with h | ⟨l',hl',ht⟩
      · exact False.elim (Nat.not_le_of_lt l.isLt h)
      · exact ⟨hr.1.1, ht.trans (hmono hl')⟩
    · intro hr
      have hi := (index_iff b w j r l.val).2 (Or.inr ⟨l, le_rfl, hr.2⟩)
      let a := (enum j).symm ⟨thresholdIndex b w j r, hi.trans_lt (l.isLt.trans_le (Nat.sub_le _ _))⟩
      refine ⟨a, ?_, ⟨hr.1, hr.2.trans (hbounds l).2⟩, ?_⟩
      · simpa [first,a] using hi
      · simp [a]
  rw [hset, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (hbounds l).1]

theorem tv_as_event {B : Type} [Fintype B] (p q : B → ℝ) (hp : IsProbability p) (hq : IsProbability q) :
    ∃ s : Finset B, tv p q = (∑ a ∈ s, p a) - ∑ a ∈ s, q a := by
  classical
  let s := Finset.univ.filter fun a => q a ≤ p a
  refine ⟨s, ?_⟩
  have h a : |p a - q a| = 2 * (if q a ≤ p a then p a - q a else 0) - (p a - q a) := by
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
  simp only [tv, h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hp.2, hq.2]
  dsimp [s]
  ring

theorem index_stable (b : ℝ) (w w' : Coord A → ℝ) (j : I) (r : ℝ)
    (h : ∀ l, (r ≤ theta b w j l ↔ r ≤ theta b w' j l)) :
    thresholdIndex b w j r = thresholdIndex b w' j r := by
  apply le_antisymm
  · apply (index_iff ..).2
    rcases (index_iff b w' j r _).1 le_rfl with hle | ⟨l,hl,hr⟩
    · exact Or.inl hle
    · exact Or.inr ⟨l,hl,(h l).2 hr⟩
  · apply (index_iff ..).2
    rcases (index_iff b w j r _).1 le_rfl with hle | ⟨l,hl,hr⟩
    · exact Or.inl hle
    · exact Or.inr ⟨l,hl,(h l).1 hr⟩

theorem phi_tv (b : ℝ) (hb : b ≤ 1) (w w' : Coord A → ℝ) (j : I) (hm : 0 < Fintype.card (A j)) :
    tv (phi b w j) (phi b w' j) ≤ (1 - b) * ∑ l : Cut A j, |w ⟨j,l⟩ - w' ⟨j,l⟩| := by
  classical
  obtain ⟨s, hs⟩ := tv_as_event _ _ (phi_probability b w j hm) (phi_probability b w' j hm)
  let region (x : Coord A → ℝ) := ⋃ a ∈ s, fiber b x j a
  let strip (l : Cut A j) := uIcc (theta b w j l) (theta b w' j l)
  have hreg (x : Coord A → ℝ) : region x ⊆ Icc 0 1 := by
    intro r hr
    rcases mem_iUnion.mp hr with ⟨a,ha⟩
    rcases mem_iUnion.mp ha with ⟨_,hr⟩
    exact hr.1
  have hcover : region w \ region w' ⊆ ⋃ l, strip l := by
    intro r hr
    by_contra hout
    have hfix : thresholdIndex b w j r = thresholdIndex b w' j r := by
      apply index_stable
      intro l
      have h := fun (hh : r ∈ strip l) => hout (mem_iUnion.mpr ⟨l,hh⟩)
      change ¬ (min _ _ ≤ r ∧ r ≤ max _ _) at h
      constructor
      · intro hr1; by_contra hr2
        exact h ⟨(min_le_right _ _).trans (lt_of_not_ge hr2).le, hr1.trans (le_max_left _ _)⟩
      · intro hr2; by_contra hr1
        exact h ⟨(min_le_left _ _).trans (lt_of_not_ge hr1).le, hr2.trans (le_max_right _ _)⟩
    rcases mem_iUnion.mp hr.1 with ⟨a,ha⟩
    rcases mem_iUnion.mp ha with ⟨has,hr1⟩
    exact hr.2 (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨has,hr1.1,hfix.symm.trans hr1.2⟩⟩)
  have hregfin (x : Coord A → ℝ) : volume (region x) ≠ ⊤ :=
    measure_ne_top_of_subset (hreg x) (measure_Icc_lt_top (μ := volume) (a := (0 : ℝ)) (b := 1)).ne
  have hstrip (l : Cut A j) : volume.real (strip l) = (1-b) * |w ⟨j,l⟩ - w' ⟨j,l⟩| := by
    change volume.real (uIcc _ _) = _
    rw [Real.volume_real_interval, abs_sub_comm]
    calc
      _ = |(1 - b) * (w ⟨j,l⟩ - w' ⟨j,l⟩)| := by congr 1; dsimp [theta]; ring
      _ = _ := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hb)]
  rw [hs, sum_fibers, sum_fibers]
  change volume.real (region w) - volume.real (region w') ≤ _
  calc
    _ ≤ volume.real (region w \ region w') := le_measureReal_diff (hregfin w')
    _ ≤ volume.real (⋃ l, strip l) := measureReal_mono hcover (by
      exact (isCompact_iUnion (fun l : Cut A j => (show IsCompact (strip l) from isCompact_Icc))).measure_lt_top.ne)
    _ ≤ ∑ l, volume.real (strip l) := measureReal_iUnion_fintype_le _
    _ = _ := by simp only [hstrip, Finset.mul_sum]

variable [Fintype I]

omit [Fintype I] in
private theorem phi_continuous (b : ℝ) (hb : b ≤ 1) (j : I) (a : A j) (hm : 0 < Fintype.card (A j)) :
    Continuous (fun w : EuclideanSpace ℝ (Coord A) => phi b (fun c => w c) j a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  let cost (w : EuclideanSpace ℝ (Coord A)) := (1-b) * ∑ l : Cut A j, |w ⟨j,l⟩ - x ⟨j,l⟩|
  have h : Continuous cost := by
    apply continuous_const.mul
    apply continuous_finset_sum
    intro l _
    exact ((PiLp.continuous_apply 2 (fun _ : Coord A => ℝ) ⟨j,l⟩).sub continuous_const).abs
  refine squeeze_zero (g := cost) (fun _ => dist_nonneg) (fun w => ?_) ?_
  · rw [Real.dist_eq]
    exact (coordinate_abs_sub_le_tv (phi_probability b (fun c => w c) j hm)
      (phi_probability b (fun c => x c) j hm) a).trans (phi_tv b hb _ _ j hm)
  · simpa [cost] using (h.continuousAt (x := x)).tendsto

theorem thresholdStatement_proved (g : BaseGame I A) (b : ℝ) : ThresholdStatement g b := by
  classical
  intro hA hb hb'
  have hb1 : b ≤ 1 := by linarith
  have hm (i : I) : 0 < Fintype.card (A i) := (by have := hA i; omega)
  refine ⟨fun w j => phi_probability b w j (hm j), phi_cumulative b,
    fun w w' j => phi_tv b hb1 w w' j (hm j), ?_, ?_⟩
  · apply (PiLp.continuous_toLp 2 (fun _ : PayCoord A => ℝ)).comp
    apply continuous_pi
    rintro ⟨i,a⟩
    unfold score
    apply continuous_finset_sum
    intro c _
    apply Continuous.mul _ continuous_const
    apply continuous_finset_prod
    intro j _
    exact phi_continuous b hb1 j.val (c j) (hm _)
  · have hG : 0 ≤ payoffBound g := Real.sSup_nonneg (by rintro _ ⟨_,rfl⟩; exact abs_nonneg _)
    have hval (w : EuclideanSpace ℝ (Coord A)) (p : PayCoord A) : |V g b w p| ≤ payoffBound g := by
      obtain ⟨i,a⟩ := p
      let q (c : Opp A i) := ∏ j : {j : I // j ≠ i}, phi b (fun d => w d) j.1 (c j)
      have hq (c : Opp A i) : 0 ≤ q c := Finset.prod_nonneg (fun j _ => (phi_probability b _ _ (hm _)).1 _)
      have ht : ∑ c, q c = 1 := by
        dsimp [q]
        rw [← Fintype.prod_sum]
        simp only [fun j => (phi_probability b (fun d => w d) j (hm j)).2, Finset.prod_const_one]
      show |∑ c : Opp A i, q c * g i (insert i a c)| ≤ _
      calc
        _ ≤ ∑ c : Opp A i, |q c * g i (insert i a c)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Opp A i, q c * payoffBound g := by
          apply Finset.sum_le_sum
          intro c _
          rw [abs_mul,abs_of_nonneg (hq c)]
          apply mul_le_mul_of_nonneg_left _ (hq c)
          exact le_csSup (Set.finite_range _).bddAbove ⟨(i,insert i a c),rfl⟩
        _ = _ := by rw [← Finset.sum_mul, ht, one_mul]
    have hnorm (w : EuclideanSpace ℝ (Coord A)) :
        ‖V g b w‖ ≤ payoffBound g * Real.sqrt (Fintype.card (PayCoord A)) := by
      rw [EuclideanSpace.norm_eq]
      calc
        _ ≤ Real.sqrt (∑ _p : PayCoord A, (payoffBound g) ^ 2) := by
          apply Real.sqrt_le_sqrt
          exact Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (by positivity) (hval w p) 2
        _ = _ := by simp [mul_comm]; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hG]
    refine ⟨fun w => le_csSup ⟨_,by rintro _ ⟨z,rfl⟩; exact hnorm z⟩ ⟨w,rfl⟩, ?_⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨w,rfl⟩
    exact hnorm w

end KM.V3.Geometry
