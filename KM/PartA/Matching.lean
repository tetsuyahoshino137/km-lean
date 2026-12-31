import KM.PartA.MatchingTargets

/-!
Shifts and counting for the last two subsections of the comparison proof.
A translation modulo J explicitly extends the matching to a permutation.
-/
noncomputable section
open Classical
namespace KM.PartA

section Average

variable {D Y : Type} [Fintype D] [Fintype Y]
open scoped Fin.CommRing

lemma avg_shift {J : ℕ} [NeZero J] (m : D → ℤ) (g : (D → Fin J) → ℝ) :
    avg (fun z => g (shift m z)) = avg g := by
  unfold avg
  congr 1
  exact Equiv.sum_comp (Equiv.addRight (fun d => (m d : Fin J))) g

lemma tv_avg_le {S : Type} [Fintype S] (f g : S → Y → ℝ) :
    tv (fun y => avg fun z => f z y) (fun y => avg fun z => g z y) ≤
      avg (fun z => tv (f z) (g z)) := by
  have h := tv_actionMeasure_le (fun _ : S => (1 : ℝ) / Fintype.card S) f g
    (fun _ => by positivity)
  have heq (p : S → Y → ℝ) : actionMeasure (fun _ : S => (1 : ℝ) / Fintype.card S) p =
      fun y => avg fun z => p z y := by
    funext y
    simp only [avg, actionMeasure, one_div_mul_eq_div, ← Finset.sum_div]
  rw [heq, heq] at h
  simpa only [avg, one_div_mul_eq_div, ← Finset.sum_div] using h

lemma loss_eq {J : ℕ} [NeZero J] (m : D → ℤ) :
    loss J m = (((matched J m)ᶜ.card : ℕ) : ℝ) / Fintype.card (D → Fin J) := by
  have h : (Fintype.card (D → Fin J) : ℝ) ≠ 0 := by positivity
  rw [loss, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), sub_div, div_self h]

/-- The unmatched part contributes at most its mass. -/
theorem averagingStatement_proved : averagingStatement (D := D) (Y := Y) := by
  intro J inst m f g hf hg
  let r := fun z => tv (f z) (g (shift m z))
  have hperm : (fun y => avg fun z => g z y) =
      fun y => avg fun z => g (shift m z) y :=
    funext fun y => (avg_shift m (fun z => g z y)).symm
  rw [hperm]
  apply (tv_avg_le f (fun z => g (shift m z))).trans
  change avg r ≤ loss J m + (∑ z ∈ matched J m, r z) / _
  have hc : (∑ z ∈ (matched J m)ᶜ, r z) ≤ ((matched J m)ᶜ.card : ℝ) := by
    calc
      _ ≤ ∑ _z ∈ (matched J m)ᶜ, (1 : ℝ) :=
        Finset.sum_le_sum fun z _ => tv_le_one (hf z) (hg _)
      _ = _ := by simp
  rw [loss_eq, avg, ← Finset.sum_add_sum_compl (matched J m) r, add_div, add_comm]
  exact add_le_add (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)) le_rfl

end Average

section Counting

variable {D : Type} [Fintype D] [DecidableEq D] {J : ℕ}

/-- If all points in a set of indices are separated by less than b
steps, the set contains at most b indices. -/
lemma interval_count (s : Finset (Fin J)) (b : ℕ)
    (hs : ∀ u ∈ s, ∀ v ∈ s, v.val < u.val + b) : s.card ≤ b := by
  by_cases h : s.Nonempty
  · have hsub : s ⊆ Finset.Icc (s.min' h) (s.max' h) := fun u hu =>
      Finset.mem_Icc.mpr ⟨s.min'_le u hu, s.le_max' u hu⟩
    apply (Finset.card_le_card hsub).trans
    rw [Fin.card_Icc]
    have := hs _ (s.min'_mem h) _ (s.max'_mem h)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Group signals by every coordinate other than d. -/
lemma coordinate_count (d : D) (s : Finset (D → Fin J)) (b : ℕ)
    (hs : ∀ u ∈ s, ∀ v ∈ s, (∀ e, e ≠ d → u e = v e) → (v d).val < (u d).val + b) :
    s.card ≤ J ^ (Fintype.card D - 1) * b := by
  let rest (z : D → Fin J) : {e : D // e ≠ d} → Fin J := fun e => z e
  have hcard : Fintype.card {e : D // e ≠ d} = Fintype.card D - 1 := by
    rw [Fintype.card_subtype_compl (fun e => e = d), Fintype.card_subtype_eq]
  have hall : Set.MapsTo rest (↑s) (↑(Finset.univ : Finset ({e : D // e ≠ d} → Fin J))) :=
    fun _ _ => Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hall]
  calc
    _ ≤ ∑ _ : {e : D // e ≠ d} → Fin J, b := by
      apply Finset.sum_le_sum
      intro w _
      let t := s.filter (fun z => rest z = w)
      have hoff (u : D → Fin J) (hu : u ∈ t) (v : D → Fin J) (hv : v ∈ t) :
          ∀ e, e ≠ d → u e = v e := by
        have heq := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
        exact fun e he => congrFun heq ⟨e, he⟩
      have hinj : Set.InjOn (fun z => z d) (↑t : Set (D → Fin J)) := by
        intro u hu v hv huv
        funext e
        by_cases he : e = d
        · subst e
          exact huv
        · exact hoff u hu v hv e he
      change t.card ≤ b
      rw [← Finset.card_image_iff.mpr hinj]
      apply interval_count
      intro i hi j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      exact hs u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 (hoff u hu v hv)
    _ = _ := by simp [hcard]

/-- Convert a coordinate count to a fraction. -/
lemma coordinate_fraction [NeZero J] (d : D) (s : Finset (D → Fin J)) (b : ℕ)
    (hs : ∀ u ∈ s, ∀ v ∈ s, (∀ e, e ≠ d → u e = v e) → (v d).val < (u d).val + b) :
    (s.card : ℝ) / Fintype.card (D → Fin J) ≤ (b : ℝ) / J := by
  have h := coordinate_count d s b hs
  have hD : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨d⟩
  have hJ : 0 < J := NeZero.pos J
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  rw [Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ J ^ (Fintype.card D - 1) * b * J := Nat.mul_le_mul_right J h
    _ = b * J ^ Fintype.card D := by
      rw [mul_comm _ b, mul_assoc, ← pow_succ, Nat.sub_add_cancel hD]

lemma union_fraction (s : Finset (D → Fin J)) (t : D → Finset (D → Fin J)) (r : ℝ)
    (hs : ∀ z ∈ s, ∃ d, z ∈ t d)
    (ht : ∀ d, ((t d).card : ℝ) / Fintype.card (D → Fin J) ≤ r) :
    (s.card : ℝ) / Fintype.card (D → Fin J) ≤ Fintype.card D * r := by
  have hsub : s ⊆ Finset.univ.biUnion t := by
    intro z hz
    obtain ⟨d, hd⟩ := hs z hz
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, hd⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ (↑(∑ d, (t d).card) : ℝ) / Fintype.card (D → Fin J) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = ∑ d, ((t d).card : ℝ) / Fintype.card (D → Fin J) := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ _d : D, r := Finset.sum_le_sum fun d _ => ht d
    _ = _ := by simp

end Counting

section NearTie

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- A is a maximizing action and some other action is within the threshold.
Equivalently, the largest payoff among the other actions is in that interval. -/
def closeAt {B : Type} (f : B → ℝ) (r : ℝ) (a : B) : Prop :=
  (∀ b, f b ≤ f a) ∧ ∃ b, b ≠ a ∧ f a ≤ f b + r

lemma closeAt_of_no_gap {B : Type} [Fintype B] [Nonempty B]
    (f : B → ℝ) (r : ℝ) (h : ¬HasGap f r) : ∃ a, closeAt f r a := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨a, fun b => ha b (Finset.mem_univ _), ?_⟩
  by_contra hbad
  exact h ⟨a, fun b hb => lt_of_not_ge (fun hn => hbad ⟨b, hb, hn⟩)⟩

lemma closeAt_span {B : Type} {f g : B → ℝ} {a : B} {r : ℝ}
    (hf : closeAt f r a) (hg : closeAt g r a) (h : ∀ b, b ≠ a → f b = g b) :
    g a ≤ f a + r := by
  obtain ⟨b, hb, hgap⟩ := hg.2
  rw [← h b hb] at hgap
  exact hgap.trans (add_le_add_right (hf.1 b) _)

lemma grid_span {W : ℝ} {N J : ℕ} (h : 0 < mesh W J)
    (x : ℝ) (u v : Fin J)
    (hspan : x + grid W v ≤ x + grid W u + 2 * (N : ℝ) * mesh W J) :
    v.val < u.val + (2*N + 1) := by
  unfold grid at hspan
  have hreal : (v.val : ℝ) ≤ u.val + 2 * (N : ℝ) := by
    apply le_of_mul_le_mul_right _ h
    linarith
  have hnat : v.val ≤ u.val + 2*N := by exact_mod_cast hreal
  omega

/-- At most 2N+1 values for a given component, then a union over all d components. -/
theorem nearTieStatement_proved : nearTieStatement (A := A) := by
  intro W N J inst hW hA x
  have hJ : 0 < J := NeZero.pos J
  have hm : 0 < mesh W J := div_pos hW (by positivity)
  let r := 2 * (N : ℝ) * mesh W J
  let f (z : Sig A J) (i : I) (b : A i) := x ⟨i,b⟩ + grid W (z ⟨i,b⟩)
  let t (d : Σ i, A i) : Finset (Sig A J) :=
    Finset.univ.filter fun z => closeAt (f z d.1) r d.2
  have hs : ∀ z ∈ nearTies W N J x, ∃ d, z ∈ t d := by
    intro z hz
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hz).2
    haveI : Nonempty (A i) := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) (hA i))
    obtain ⟨a, ha⟩ := closeAt_of_no_gap (f z i) r hi
    exact ⟨⟨i,a⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have ht (d : Σ i, A i) : ((t d).card : ℝ) / Fintype.card (Sig A J) ≤
      ((2*N+1 : ℕ) : ℝ) / J := by
    rcases d with ⟨i,a⟩
    refine coordinate_fraction (D := Sigma A) (J := J) ⟨i,a⟩ (t ⟨i,a⟩) (2*N+1) ?_
    intro u hu v hv hoff
    refine grid_span (N := N) hm (x ⟨i,a⟩) (u ⟨i,a⟩) (v ⟨i,a⟩) ?_
    have hf : closeAt (f u i) r a := (Finset.mem_filter.mp hu).2
    have hg : closeAt (f v i) r a := (Finset.mem_filter.mp hv).2
    refine closeAt_span hf hg ?_
    intro b hb
    have hne : (⟨i,b⟩ : Σ i, A i) ≠ ⟨i,a⟩ := by simpa using hb
    simp only [f, hoff _ hne]
  simpa only [Fintype.card_sigma, dimA, alpha, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, ← mul_div_assoc] using union_fraction _ _ _ hs ht

end NearTie

/-- Transport the generic statement to an arbitrary enumeration of the grid. -/
lemma averaging_enumeration {D Y : Type} [Fintype D] [Fintype Y] (J : ℕ) [NeZero J]
    (m : D → ℤ) (f g : (D → Fin J) → Y → ℝ)
    (hf : ∀ z, IsProbability (f z)) (hg : ∀ z, IsProbability (g z))
    (e : Fintype (D → Fin J)) :
    tv (fun y => @avg _ e fun z => f z y) (fun y => @avg _ e fun z => g z y) ≤
      loss J m + (∑ z ∈ matched J m, tv (f z) (g (shift m z))) /
        @Fintype.card (D → Fin J) e := by
  rw [Subsingleton.elim e (Pi.instFintype : Fintype (D → Fin J))]
  exact averagingStatement_proved J m f g hf hg

lemma averaging_sig {I Y : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [Fintype Y] (J : ℕ) [NeZero J] (m : (Σ i, A i) → ℤ) (f g : Sig A J → Y → ℝ)
    (hf : ∀ z, IsProbability (f z)) (hg : ∀ z, IsProbability (g z)) :
    tv (fun y => avg fun z => f z y) (fun y => avg fun z => g z y) ≤
      loss J m + (∑ z ∈ matched J m, tv (f z) (g (shift m z))) /
        Fintype.card (Sig A J) :=
  averaging_enumeration J m f g hf hg (inferInstance : Fintype (Sig A J))

section Displacement

variable {D : Type} {J : ℕ} [NeZero J]

open scoped Fin.CommRing in
lemma shift_val [Fintype D] (m : D → ℤ) {z : D → Fin J}
    (hz : z ∈ matched J m) (d : D) :
    ((shift m z d).val : ℤ) = (z d).val + m d := by
  obtain ⟨lo, hi⟩ := (Finset.mem_filter.mp hz).2 d
  let r := (z d).val + m d
  let v : Fin J := ⟨r.toNat, by dsimp [r]; omega⟩
  have hv : (v.val : ℤ) = (z d).val + m d := Int.toNat_of_nonneg lo
  have he : shift m z d = v := by
    have h : ((v.val : ℤ) : Fin J) = (((z d).val + m d : ℤ) : Fin J) := congrArg _ hv
    rw [Int.cast_natCast, Fin.cast_val_eq_self, Int.cast_add, Int.cast_natCast,
      Fin.cast_val_eq_self] at h
    exact h.symm
  rw [he, hv]

lemma grid_shift [Fintype D] (W : ℝ) (m : D → ℤ) {z : D → Fin J}
    (hz : z ∈ matched J m) (d : D) :
    grid W (shift m z d) = grid W (z d) + (m d : ℝ) * mesh W J := by
  have h : ((shift m z d).val : ℝ) = (z d).val + (m d : ℝ) := by
    exact_mod_cast shift_val m hz d
  rw [grid, grid, h]
  ring

lemma round_properties (r : ℝ) :
    |(roundTowardZero r : ℝ)| ≤ |r| ∧ |r - (roundTowardZero r : ℝ)| < 1 := by
  unfold roundTowardZero
  split_ifs with hr
  · have h₁ := Int.le_ceil r
    have h₂ := Int.ceil_lt_add_one r
    have h₃ : (⌈r⌉ : ℝ) ≤ 0 := by
      have hz : ⌈r⌉ ≤ (0 : ℤ) := Int.ceil_le.mpr (by simpa using hr.le)
      exact_mod_cast hz
    rw [abs_of_nonpos h₃, abs_of_neg hr, abs_lt]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have h₁ := Int.floor_le r
    have h₂ := Int.lt_floor_add_one r
    have h₃ : (⌊r⌋ : ℝ) ≥ 0 := by exact_mod_cast Int.floor_nonneg.mpr (le_of_not_gt hr)
    rw [abs_of_nonneg h₃, abs_of_nonneg (le_of_not_gt hr), abs_lt]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma round_steps (x h : ℝ) (hh : 0 < h) :
    |(roundTowardZero (x/h) : ℝ)| * h ≤ |x| ∧
    |x - (roundTowardZero (x/h) : ℝ) * h| < h := by
  obtain ⟨hlo, hhi⟩ := round_properties (x/h)
  rw [abs_div, abs_of_pos hh] at hlo
  have h' := mul_lt_mul_of_pos_right hhi hh
  rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, sub_mul, div_mul_cancel₀ _ hh.ne',
    one_mul] at h'
  exact ⟨(le_div_iff₀ hh).mp hlo, h'⟩

lemma lost_fraction [Fintype D] (m : D → ℤ) (r : ℝ)
    (h : ∀ d, ((m d).natAbs : ℝ) / J ≤ r) :
    loss J m ≤ (Fintype.card D : ℝ) * r := by
  let bad (d : D) := Finset.univ.filter fun z : D → Fin J =>
    ¬ (0 ≤ (z d).val + m d ∧ (z d).val + m d < (J : ℤ))
  rw [loss_eq]
  refine union_fraction _ bad _ ?_ ?_
  · intro z hz
    simp only [Finset.mem_compl, matched, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall] at hz
    obtain ⟨d, hd⟩ := hz
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  · intro d
    refine (coordinate_fraction d (bad d) (m d).natAbs ?_).trans (h d)
    intro u hu v hv _
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have := (u d).isLt
    have := (v d).isLt
    omega

end Displacement

section Payoff

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

theorem widthStatement_proved : widthStatement (A := A) := by
  intro g hI hA
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hI)
  have hpos : 0 < dimA A := by
    unfold dimA
    exact lt_of_lt_of_le (lt_of_lt_of_le (by decide) (hA i))
      (Finset.single_le_sum (f := fun j => Fintype.card (A j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  unfold width
  exact ⟨mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)⟩

lemma tv_le_pDist (q q' : ∀ i, A i → ℝ) (i : I) :
    tv (q i) (q' i) ≤ pDist q q' :=
  le_ciSup (Finite.bddAbove_range (fun j => tv (q j) (q' j))) i

lemma pDist_nonneg [Nonempty I] (q q' : ∀ i, A i → ℝ) : 0 ≤ pDist q q' := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (tv_nonneg _ _).trans (tv_le_pDist q q' i)

lemma spread_nonneg [Nonempty I] [∀ i, Nonempty (A i)] (g : BaseGame I A) : 0 ≤ spread g := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a⟩ : Nonempty (ActionProfile I A) := inferInstance
  refine le_ciSup_of_le (Finite.bddAbove_range _) i (sub_nonneg.mpr ?_)
  exact (ciInf_le (Finite.bddBelow_range (g i)) a).trans (le_ciSup (Finite.bddAbove_range _) a)

/-- Centering at the midpoint of the payoff range converts the L¹ bound
into the TV estimate with the precise factor M. -/
lemma tv_linear_bound {Y : Type} [Fintype Y] (p q f : Y → ℝ)
    (hp : IsProbability p) (hq : IsProbability q)
    (c M : ℝ) (hf : ∀ a, |f a - c| ≤ M/2) :
    |(∑ a, p a * f a) - ∑ a, q a * f a| ≤ M * tv p q := by
  have heq : (∑ a, p a * f a) - ∑ a, q a * f a = ∑ a, (p a - q a) * (f a - c) := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, hq.2]
    ring
  rw [heq]
  calc
    _ ≤ ∑ a, |(p a - q a) * (f a - c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |p a - q a| * (M/2) := Finset.sum_le_sum fun a _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf a) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, tv]; ring

lemma product_tv_bound (q q' : ∀ i, A i → ℝ)
    (hq : ∀ i, IsProbability (q i)) (hq' : ∀ i, IsProbability (q' i))
    (p : ℝ) (h : ∀ i, tv (q i) (q' i) ≤ p) :
    tv (jointLaw q) (jointLaw q') ≤ (Fintype.card I : ℝ) * p := by
  apply (tv_jointLaw_le_sum hq hq').trans
  calc
    _ ≤ ∑ _ : I, p := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- Apply the one-factor-at-a-time product estimate for the opponents. -/
lemma product_payoff_bound [dec : DecidableEq I] (q q' : ∀ i, A i → ℝ)
    (hq : ∀ i, IsProbability (q i)) (hq' : ∀ i, IsProbability (q' i))
    (p : ℝ) (h : ∀ i, tv (q i) (q' i) ≤ p)
    (f : (∀ i, A i) → ℝ) (c M : ℝ) (hM : 0 ≤ M) (hf : ∀ a, |f a - c| ≤ M/2) :
    |(∑ a, (∏ i, q i (a i)) * f a) - ∑ a, (∏ i, q' i (a i)) * f a| ≤
      (Fintype.card I : ℝ) * M * p := by
  rw [Subsingleton.elim dec (Classical.decEq I)]
  clear dec
  apply (tv_linear_bound (jointLaw q) (jointLaw q') f
    (jointLaw_isProbability hq) (jointLaw_isProbability hq') c M hf).trans
  rw [mul_comm _ M, mul_assoc]
  exact mul_le_mul_of_nonneg_left (product_tv_bound q q' hq hq' p h) hM

lemma delta_bound (E : Elaboration I A) (g : BaseGame I A)
    (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (q q' : ∀ i, A i → ℝ)
    (hq : ∀ i, IsProbability (q i)) (hq' : ∀ i, IsProbability (q' i)) (d : Σ i, A i) :
    |delta E g q q' d| ≤ ((Fintype.card I : ℝ)-1) * spread g * pDist q q' := by
  rcases d with ⟨i,b⟩
  haveI : Nonempty I := ⟨i⟩
  haveI : ∀ j, Nonempty (A j) := fun j =>
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) (hA j))
  have hcard : (Fintype.card {j : I // j ≠ i} : ℝ) = (Fintype.card I : ℝ) - 1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq,
      Nat.cast_sub (by omega), Nat.cast_one]
  let c := ((⨆ a, g i a) + (⨅ a, g i a)) / 2
  have hspan : (⨆ a, g i a) - (⨅ a, g i a) ≤ spread g :=
    le_ciSup (Finite.bddAbove_range (fun j => (⨆ a, g j a) - (⨅ a, g j a))) i
  have hmid (a : ActionProfile I A) : |g i a - c| ≤ spread g / 2 := by
    have hlo := ciInf_le (Finite.bddBelow_range (g i)) a
    have hhi := le_ciSup (Finite.bddAbove_range (g i)) a
    unfold c
    rw [abs_le]
    constructor <;> linarith
  rw [← hcard]
  exact product_payoff_bound (I := {j : I // j ≠ i}) (A := fun j => A j)
    (fun j => q j) (fun j => q' j) (fun j => hq j) (fun j => hq' j)
    (pDist q q') (fun j => tv_le_pDist q q' j)
    (fun a => g i (E.insertAction i b a)) c (spread g) (spread_nonneg g) (fun a => hmid _)

end Payoff

section Matching

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

lemma lost_step_bound {W : ℝ} {J : ℕ} [NeZero J] (hW : 0 < W)
    (x C : ℝ) (hx : |x| ≤ C) :
    ((roundTowardZero (x / mesh W J)).natAbs : ℝ) / J ≤ C / W := by
  have hJ : 0 < J := NeZero.pos J
  have hJ' : 0 < (J : ℝ) := by positivity
  have hm : 0 < mesh W J := div_pos hW hJ'
  have hs := (round_steps x (mesh W J) hm).1.trans hx
  rw [Int.cast_natAbs, Int.cast_abs, div_le_div_iff₀ hJ' hW]
  rw [mesh, ← mul_div_assoc, div_le_iff₀ hJ'] at hs
  exact hs

/-- Size of the unmatched set after rounding all payoff differences
towards zero. The same width works for every choice of the two profiles. -/
lemma loss_bound (E : Elaboration I A) (g : BaseGame I A) (J : ℕ) [NeZero J]
    (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (q q' : ∀ i, A i → ℝ)
    (hd : ∀ d, |delta E g q q' d| ≤ ((Fintype.card I : ℝ) - 1) * spread g * pDist q q') :
    loss J (move E g J q q') ≤ pDist q q' / 2 := by
  obtain ⟨hw, hwidth⟩ := widthStatement_proved g hI hA
  haveI : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hI)
  let C := ((Fintype.card I : ℝ) - 1) * spread g * pDist q q'
  refine (lost_fraction (J := J) (move E g J q q') (C / width g)
    (fun d => lost_step_bound hw _ C (hd d))).trans ?_
  rw [Fintype.card_sigma, ← mul_div_assoc, div_le_iff₀ hw]
  change (dimA A : ℝ) * C ≤ _
  unfold C
  linarith only [mul_le_mul_of_nonneg_right hwidth (pDist_nonneg q q')]

theorem matchingStatement_proved : matchingStatement (A := A) := by
  intro E g J inst hI hA q q' hq hq'
  have hd := delta_bound E g hI hA q q' hq hq'
  refine ⟨hd, product_tv_bound q q' hq hq' _ (tv_le_pDist q q'), ?_,
    loss_bound E g J hI hA q q' hd⟩
  intro x x' r hr z hz d
  let m := move E g J q q'
  have hJ : 0 < J := NeZero.pos J
  have hm : 0 < mesh (width g) J :=
    div_pos (widthStatement_proved g hI hA).1 (by positivity)
  have hround : |delta E g q q' d - (m d : ℝ) * mesh (width g) J| < mesh (width g) J :=
    (round_steps _ _ hm).2
  rw [grid_shift (width g) m hz d]
  calc
    _ = |(x d - x' d) + (delta E g q q' d - (m d : ℝ) * mesh (width g) J)| := by
      unfold delta
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hr d) hround.le)

end Matching

end KM.PartA
