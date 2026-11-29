import KM.V3.ResponseGap
import KM.V3.Threshold
import KM.V3.Averaging

noncomputable section
open scoped BigOperators
open MeasureTheory Set

namespace KM.V3.Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

private theorem finite_unit {S : Set ℝ} (h : S ⊆ Icc 0 1) : volume S ≠ ⊤ :=
  (measure_lt_top_of_subset h (measure_Icc_lt_top.ne)).ne

omit [Fintype I] in
private theorem winning_sub (b : ℝ) (i : I) (v y : A i → ℝ) (l : Cut A i) :
    winning b i v y l ⊆ Icc 0 1 := fun _ h => h.1

private theorem gap_sub {B : Type} (b : ℝ) (v y : B → ℝ) (α : ℝ) : gap b v y α ⊆ Icc 0 1 :=
  fun _ h => h.1

/-- Off the gap set the order of any two actions survives any entrywise
perturbation bounded by α. -/
private theorem stable_order {B : Type} {b s α : ℝ} {v y u : B → ℝ}
    (_hα : 0 ≤ α) (hs : s ∈ Icc 0 1) (hg : s ∉ gap b v y α)
    (herr : ∀ a, |u a - (y a + b*s*v a)| ≤ α) :
    (Function.Injective u) ∧
    ∀ a c, (y a+b*s*v a ≤ y c+b*s*v c ↔ u a ≤ u c) := by
  let w := fun a => y a + b*s*v a
  have far {a c} (hac : a ≠ c) : 2*α < |w a-w c| :=
    lt_of_not_ge (fun h => hg ⟨hs,a,c,hac,h⟩)
  have strict {a c} (hac : a ≠ c) (h : w a ≤ w c) : u a < u c := by
    have hh := far hac
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
    have ha := abs_le.mp (herr a)
    have hc := abs_le.mp (herr c)
    change -α ≤ u a - w a ∧ u a - w a ≤ α at ha
    change -α ≤ u c - w c ∧ u c - w c ≤ α at hc
    linarith
  constructor
  · intro a c heq
    by_contra hac
    rcases le_total (w a) (w c) with h|h
    · exact (strict hac h).ne heq
    · exact (strict (Ne.symm hac) h).ne heq.symm
  · intro a c
    by_cases hac : a = c
    · simp [hac]
    · constructor
      · exact fun h => (strict hac h).le
      · intro h
        by_contra! H
        exact (strict (Ne.symm hac) H.le).not_ge h

omit [Fintype I] in
private theorem winning_stable (b : ℝ) (i : I) (v y y' : A i → ℝ) (l : Cut A i)
    {s : ℝ} (hs : s ∈ Icc 0 1) (hg : s ∉ gap b v y ‖y-y'‖) :
    s ∈ winning b i v y l ↔ s ∈ winning b i v y' l := by
  let α := ‖y-y'‖
  have herr (a : A i) : |(y' a + b*s*v a) - (y a+b*s*v a)| ≤ α := by
    rw [add_sub_add_right_eq_sub, abs_sub_comm]
    exact norm_le_pi_norm (y-y') a
  obtain ⟨hinj,hord⟩ := stable_order (norm_nonneg (y-y')) hs hg herr
  have hy : s ∉ gap b v y 0 := by
    rintro ⟨_,a,c,hac,h⟩
    exact hg ⟨hs,a,c,hac,h.trans (by linarith [norm_nonneg (y-y')])⟩
  have hy' : s ∉ gap b v y' 0 := by
    rintro ⟨_,a,c,hac,h⟩
    have heq : (y' a+b*s*v a)-(y' c+b*s*v c) = 0 := by
      apply abs_eq_zero.mp
      exact le_antisymm (by linarith) (abs_nonneg _)
    exact hac (hinj (sub_eq_zero.mp heq))
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [hs,hy,hy',not_false_eq_true,true_and]
  exact exists_congr (fun a => and_congr_right' (forall_congr' (fun c => hord c a)))

omit [Fintype I] in
theorem response_coordinate_lipschitz (b : ℝ) (i : I) (v y y' : A i → ℝ) (l : Cut A i)
    (hb : 0 < b) (h2 : 2 ≤ Fintype.card (A i)) (hv : Function.Injective v) :
    |response b i v y l - response b i v y' l| ≤ respLip b i v * ‖y-y'‖ := by
  let S := winning b i v y l
  let T := winning b i v y' l
  let G := gap b v y ‖y-y'‖
  have hg : volume.real G ≤ _ := gapStatement_proved b i v hb h2 hv y _ (norm_nonneg _)
  have subS := winning_sub b i v y l
  have subT := winning_sub b i v y' l
  have subG := gap_sub b v y ‖y-y'‖
  have hs : S ⊆ T ∪ G := by
    intro s h
    by_cases h' : s ∈ G
    · exact Or.inr h'
    · exact Or.inl ((winning_stable b i v y y' l h.1 h').mp h)
  have ht : T ⊆ S ∪ G := by
    intro s h
    by_cases h' : s ∈ G
    · exact Or.inr h'
    · exact Or.inl ((winning_stable b i v y y' l h.1 h').mpr h)
  have HA := (measureReal_mono hs (finite_unit (union_subset subT subG))).trans (measureReal_union_le T G)
  have HB := (measureReal_mono ht (finite_unit (union_subset subS subG))).trans (measureReal_union_le S G)
  change |volume.real S - volume.real T| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [Fintype I] in
private theorem cumulative_bounds (i : I) (μ : DiscreteProb (A i)) (l : Cut A i) :
    cum i (μ : A i → ℝ) l ∈ Icc 0 1 := by
  classical
  constructor
  · apply Finset.sum_nonneg
    intro a _
    split_ifs <;> first | exact μ.nonneg a | rfl
  · rw [← μ.finite_total]
    apply Finset.sum_le_sum
    intro a _
    split_ifs <;> first | exact μ.nonneg a | rfl

private theorem bounded_cumulatives : Bornology.IsBounded (P (A := A)) := by
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨Real.sqrt (Fintype.card (Coord A)), ?_⟩
  rintro w ⟨μ,hμ⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hc (c : Coord A) : |w c| ≤ 1 := by
    rcases c with ⟨j,l⟩
    rw [hμ]
    have h := cumulative_bounds j (μ j) l
    exact (abs_of_nonneg h.1).trans_le h.2
  simpa using Comparison.norm_le_of_coordinates w zero_le_one hc

omit [Fintype I] in
private theorem response_mem (b : ℝ) (v : ∀ i, A i → ℝ) (h2 : ∀ i, 2 ≤ Fintype.card (A i))
    (y : EuclideanSpace ℝ (PayCoord A)) : f b v y ∈ P := by
  let w := fun c : Coord A => f b v y c
  have lim (i : I) (l : Cut A i) : w ⟨i,l⟩ ∈ Icc 0 1 := by
    change volume.real (winning b i (v i) (fun a => y ⟨i,a⟩) l) ∈ Icc 0 1
    constructor
    · exact measureReal_nonneg
    · have hh := measureReal_mono (μ := volume) (winning_sub b i (v i) (fun a => y ⟨i,a⟩) l)
          (measure_Icc_lt_top (μ := volume)).ne
      simpa [Real.volume_real_Icc_of_le zero_le_one] using hh
  have mono (i : I) : Monotone (fun l => w ⟨i,l⟩) := by
    intro l t h
    apply measureReal_mono (h₂ := finite_unit (winning_sub _ _ _ _ _))
    rintro s ⟨hs,hg,a,ha,hm⟩
    exact ⟨hs,hg,a,ha.trans h,hm⟩
  let μ := fun j => phi 0 w j
  have prob (j : I) : IsProbability (μ j) := phi_probability 0 w j (by linarith [h2 j])
  refine ⟨fun j => ⟨μ j,(prob j).1, (hasSum_fintype _).summable, by
    rw [tsum_fintype]; exact (prob j).2⟩, ?_⟩
  intro j l
  change w ⟨j,l⟩ = cum j (μ j) l
  have ht (l : Cut A j) : theta 0 w j l = w ⟨j,l⟩ := by simp [theta]
  have hgeom := phi_cumulative 0 w j (fun t => ht t ▸ lim j t)
    (fun t u htu => by rw [ht,ht]; exact mono j htu) l
  exact (hgeom.trans (ht l)).symm

private theorem full_lipschitz (b : ℝ) (v : ∀ i, A i → ℝ)
    (hb : 0 < b) (h2 : ∀ i, 2 ≤ Fintype.card (A i)) (hv : ∀ i, Function.Injective (v i))
    (y y' : EuclideanSpace ℝ (PayCoord A)) :
    ‖f b v y - f b v y'‖ ≤ fLip b v * ‖y-y'‖ := by
  let L := sSup (Set.range (fun i => respLip b i (v i)))
  have hLi (i : I) : 0 ≤ respLip b i (v i) := by
    dsimp [respLip]
    have hm := minGap_pos (v i) (h2 i) (hv i)
    positivity
  have li_le (i : I) : respLip b i (v i) ≤ L :=
    le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    have hL : 0 ≤ L := (hLi i₀).trans (li_le i₀)
    have hbound (c : Coord A) : |(f b v y - f b v y') c| ≤ L * ‖y-y'‖ := by
      rcases c with ⟨i,l⟩
      have this' := response_coordinate_lipschitz b i (v i) (fun a => y ⟨i,a⟩)
        (fun a => y' ⟨i,a⟩) l hb (h2 i) (hv i)
      refine this'.trans (mul_le_mul (li_le i) ?_ (norm_nonneg _) hL)
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg (y-y'))).mpr
      intro a
      exact PiLp.norm_apply_le (y-y') ⟨i,a⟩
    have H := Comparison.norm_le_of_coordinates (f b v y - f b v y') (mul_nonneg hL (norm_nonneg _)) hbound
    dsimp only [fLip]
    linarith only [H, show L * ‖y-y'‖ * Real.sqrt (Fintype.card (Coord A)) =
      Real.sqrt (Fintype.card (Coord A)) * L * ‖y-y'‖ by ring]
  · haveI : IsEmpty I := not_nonempty_iff.mp hI
    haveI : IsEmpty (Coord A) := inferInstanceAs (IsEmpty (Σ j, Cut A j))
    have : f b v y = f b v y' := Subsingleton.elim _ _
    simp [this, fLip]

def cell {J : ℕ} (k : Fin J) : Set ℝ :=
  Ioc ((k.val : ℝ)/J) (((k.val : ℝ)+1)/J)

theorem cell_unit {J : ℕ} (hJ : 0 < J) (k : Fin J) : cell k ⊆ Ioc 0 1 := by
  intro s hs
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hk : ((k.val : ℝ)+1) ≤ J := by exact_mod_cast k.isLt
  exact ⟨lt_of_le_of_lt (by positivity) hs.1, hs.2.trans ((div_le_one hj).mpr hk)⟩

theorem sum_cells {J : ℕ} (hJ : 0 < J) (S : Set ℝ) (hs : S ⊆ Icc 0 1) :
    (∑ k : Fin J, volume.real (cell k ∩ S)) = volume.real S := by
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hu : ⋃ k : Fin J, cell k = Ioc 0 1 := by
    apply Subset.antisymm (iUnion_subset (fun k => cell_unit hJ k))
    intro r hr
    have hr' : r ∈ Ioc ((0 : ℕ) / (J : ℝ)) ((J : ℝ)/J) := by simpa [hj.ne'] using hr
    obtain ⟨j,hj',hrj⟩ := (by
      simpa only [mem_iUnion, exists_prop] using
        Ioc_subset_biUnion_Ioc J (fun n : ℕ => (n : ℝ)/J) hr' :
        ∃ n ∈ Finset.range J, r ∈ Ioc ((n:ℝ)/J) (((n+1:ℕ):ℝ)/J))
    exact mem_iUnion.mpr ⟨⟨j, Finset.mem_range.mp hj'⟩, by simpa [cell] using hrj⟩
  have dis : Pairwise (fun a b : Fin J => Disjoint (cell a) (cell b)) := by
    intro a b hab
    suffices H : ∀ {a b : Fin J}, a < b → Disjoint (cell a) (cell b) by
      rcases lt_or_gt_of_ne hab with h|h
      · exact H h
      · exact (H h).symm
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have H : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hij
    exact hxj.1.not_ge (hxi.2.trans <| div_le_div_of_nonneg_right H hj.le)
  have H := measureReal_iUnion_fintype (μ := volume.restrict S) dis
    (fun _ => measurableSet_Ioc) (fun k => by
      rw [Measure.restrict_apply (show MeasurableSet (cell k) from measurableSet_Ioc)]
      exact finite_unit (inter_subset_right.trans hs))
  rw [hu, measureReal_congr (Ioc_ae_eq_Icc (μ := volume.restrict S)),
      measureReal_restrict_apply measurableSet_Icc, inter_eq_right.mpr hs] at H
  have H' (k : Fin J) : (volume.restrict S).real (cell k) = volume.real (cell k ∩ S) :=
    measureReal_restrict_apply (show MeasurableSet (cell k) from measurableSet_Ioc)
  simpa only [H'] using H.symm

theorem cell_mass {J : ℕ} (hJ : 0 < J) (k : Fin J) :
    volume.real (cell k) = 1/(J:ℝ) := by
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  rw [cell, Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (by linarith) hj.le)]
  ring

theorem cell_midpoint {J : ℕ} (hJ : 0 < J) (k : Fin J) {s : ℝ} (hs : s ∈ cell k) :
    |signal k - s| ≤ 1 / (2*(J:ℝ)) := by
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hL := (div_lt_iff₀ hj).mp hs.1
  have hR := (le_div_iff₀ hj).mp hs.2
  rw [abs_le, signal]
  constructor <;> apply (mul_le_mul_iff_left₀ hj).mp <;> field_simp <;> linarith

open Classical in
theorem local_mass_bound {U W G : Set ℝ} (hu : U ⊆ Icc 0 1) {x : ℝ}
    (hx : x ∈ Icc 0 1)
    (h : ∀ s ∈ U, s ∉ G → (if s ∈ W then (1:ℝ) else 0) = x) :
    |x * volume.real U - volume.real (U ∩ W)| ≤ volume.real (U ∩ G) := by
  classical
  let a := volume.real U
  let w := volume.real (U∩W)
  let g := volume.real (U∩G)
  have ha : 0 ≤ a := measureReal_nonneg
  have hg : 0 ≤ g := measureReal_nonneg
  have hw : w ≤ a := measureReal_mono inter_subset_left (finite_unit hu)
  have hxp : x*a ≤ a := mul_le_of_le_one_left ha hx.2
  have hxn : 0 ≤ x*a := mul_nonneg hx.1 ha
  change |x*a-w| ≤ g
  apply abs_le.mpr
  constructor
  · by_cases h1 : x = 1
    · rw [h1,one_mul]; linarith
    have hs : U∩W ⊆ U∩G := by
      intro s ⟨hs,hw⟩
      refine ⟨hs,?_⟩
      by_contra hn
      exact h1 (by simpa [hw] using (h s hs hn).symm)
    have H : w ≤ g := measureReal_mono hs (finite_unit (inter_subset_left.trans hu))
    linarith
  · by_cases h0 : x = 0
    · rw [h0,zero_mul]
      linarith [show 0 ≤ w from measureReal_nonneg]
    have hs : U ⊆ (U∩W) ∪ (U∩G) := by
      intro s hs
      by_cases hw : s ∈ W
      · exact Or.inl ⟨hs,hw⟩
      · refine Or.inr ⟨hs,?_⟩
        by_contra hn
        exact h0 (by simpa [hw] using (h s hs hn).symm)
    have H : a ≤ w+g := (measureReal_mono hs (finite_unit
      (union_subset (inter_subset_left.trans hu) (inter_subset_left.trans hu)))).trans (measureReal_union_le _ _)
    linarith
omit [Fintype I] in
private theorem probability_at_max (i : I) (μ : DiscreteProb (A i)) (u : A i → ℝ)
    (hinj : Function.Injective u)
    (hmax : ∀ a, 0 < μ a → ∀ c, u c ≤ u a) :
    ∃ a, (∀ c, u c ≤ u a) ∧ μ a = 1 ∧ ∀ c, c ≠ a → μ c = 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, 0 < μ a := by
    by_contra! H
    have zero (a) : μ a = 0 := le_antisymm (H a) (μ.nonneg a)
    have h := μ.finite_total
    simp [zero] at h
  have off (c : A i) (hc : c ≠ a) : μ c = 0 := by
    apply le_antisymm _ (μ.nonneg c)
    by_contra! hpos
    exact hc (hinj (le_antisymm (hmax a ha c) (hmax c hpos a)))
  have total : ∑ c, μ c = μ a := Fintype.sum_eq_single a off
  exact ⟨a, hmax a ha, total ▸ μ.finite_total, off⟩

omit [Fintype I] in
private theorem discrete_coordinate (b : ℝ) (i : I) (v y : A i → ℝ)
    (hb : 0 < b) (h2 : 2 ≤ Fintype.card (A i)) (hv : Function.Injective v)
    {J : ℕ} (hJ : 0 < J) {α : ℝ} (hα : 0 ≤ α) (μ : Fin J → DiscreteProb (A i))
    (e : Fin J → A i → ℝ) (he : ∀ k, ‖e k‖ ≤ α)
    (hm : ∀ k a, 0 < μ k a → ∀ c, y c+b*signal k*v c+e k c ≤ y a+b*signal k*v a+e k a)
    (l : Cut A i) :
    |(∑ k, cum i (μ k) l) / J - response b i v y l| ≤ respLip b i v * (α+b*‖v‖/(2*J)) := by
  classical
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  let α' := α + b*‖v‖/(2*J)
  have ha' : 0 ≤ α' := by dsimp [α']; positivity
  let W := winning b i v y l
  let G := gap b v y α'
  let x := fun k => cum i (μ k) l
  have key (k : Fin J) (s : ℝ) (hs : s ∈ cell k) (hout : s ∉ G) :
      (if s ∈ W then (1:ℝ) else 0) = x k := by
    let u := fun a => y a + b*signal k*v a + e k a
    have hs0 := Ioc_subset_Icc_self (cell_unit hJ k hs)
    have pert (a : A i) : |u a - (y a + b*s*v a)| ≤ α' := by
      have hsplit : u a - (y a+b*s*v a) = b*(signal k-s)*v a + e k a := by dsimp [u]; ring
      rw [hsplit]
      have hex : |e k a| ≤ α := (norm_le_pi_norm (e k) a).trans (he k)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos hb]
      have H := mul_le_mul (mul_le_mul_of_nonneg_left (cell_midpoint hJ k hs) hb.le)
        (norm_le_pi_norm v a) (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs] at H
      dsimp [α']
      linarith only [H, hex, show b*(1/(2*(J:ℝ)))*‖v‖ = b*‖v‖/(2*J) by ring]
    obtain ⟨hi,ho⟩ := stable_order ha' hs0 hout pert
    obtain ⟨a, hmax, hmass, hoff⟩ := probability_at_max i (μ k) u hi (hm k)
    have hx : x k = if first i l a then (1:ℝ) else 0 := by
      unfold x cum
      rw [Fintype.sum_eq_single a (fun c hc => by simp [hoff c hc]), hmass]
    have noTie : s ∉ gap b v y 0 := by
      rintro ⟨_,c,d,hcd,hnear⟩
      exact hout ⟨hs0,c,d,hcd,hnear.trans (by linarith)⟩
    have hwin : s ∈ W ↔ first i l a := by
      constructor
      · rintro ⟨_,_,c,hc,hmc⟩
        have eq : c = a := hi (le_antisymm (hmax c) ((ho a c).mp (hmc a)))
        simpa [eq] using hc
      · intro hc
        exact ⟨hs0,noTie,a,hc,fun c => (ho c a).mpr (hmax c)⟩
    rw [hx, if_congr hwin rfl rfl]
  have localBound (k : Fin J) :
      |x k/J - volume.real (cell k ∩ W)| ≤ volume.real (cell k ∩ G) := by
    have H := local_mass_bound ((cell_unit hJ k).trans Ioc_subset_Icc_self)
      (cumulative_bounds i (μ k) l) (key k)
    rw [cell_mass hJ] at H
    simpa [div_eq_mul_inv,x] using H
  have sumW := sum_cells hJ W (winning_sub _ _ _ _ _)
  have sumG := sum_cells hJ G (gap_sub _ _ _ _)
  change |(∑ k, x k)/J - volume.real W| ≤ _
  rw [← sumW, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun k _ => localBound k).trans
  rw [sumG]
  exact gapStatement_proved b i v hb h2 hv y α' ha'

theorem responseStatement_proved (b : ℝ) (v : ∀ i, A i → ℝ) : ResponseStatement b v := by
  intro hb hm hv
  refine ⟨⟨fun i y y' l => response_coordinate_lipschitz b i (v i) y y' l hb (hm i) (hv i),
    bounded_cumulatives, response_mem b v hm, full_lipschitz b v hb hm hv⟩, ?_⟩
  intro i J hJ y α hα μ e he hmax l
  exact discrete_coordinate b i (v i) y hb (hm i) (hv i) hJ hα μ e he hmax l

end KM.V3.Geometry
