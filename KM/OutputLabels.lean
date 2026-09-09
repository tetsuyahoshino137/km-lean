import KM.TotalVariation
import KM.Model

/-! Output-label incentives and their joint distribution, from
260908main5.tex 1405–1425 and 1529–1539.
An enumeration is represented by a finite prefix c 0,...,c last of a
sequence.  Only this prefix is ever read; component repetitions are allowed. -/

noncomputable section
open scoped BigOperators
namespace KM.OutputLabels

attribute [local instance] Classical.propDecidable

private theorem cutoff_telescoping (f : ℕ → ℝ) (last p : ℕ) (hp : p ≤ last) :
    f last + (∑ l ∈ Finset.range last, if p ≤ l then f l - f (l+1) else 0) = f p := by
  induction last with
  | zero =>
    have hp0 : p = 0 := Nat.eq_zero_of_le_zero hp
    simp [hp0]
  | succ last ih =>
    by_cases hlast : p = last+1
    · subst p
      have hz : (∑ l ∈ Finset.range (last+1),
          if last+1 ≤ l then f l - f (l+1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro l hl
        simp [Nat.not_le.mpr (Finset.mem_range.mp hl)]
      simp only [Nat.succ_eq_add_one, hz, add_zero]
    · have hp' : p ≤ last := by omega
      have hi := ih hp'
      rw [Finset.sum_range_succ, if_pos hp']
      linarith

def labelScore {B : Type*} (c : ℕ → B) (last : ℕ) (D : ℕ → ℝ) (a : B) : ℝ := by
  classical
  exact (if a = c last then 1 else 0) +
    ∑ l ∈ Finset.range last, D l *
      ((if a = c l then 1 else 0) - (if a = c (l+1) then 1 else 0))

/-- A clean label selects one common index p.  No injectivity of the
component enumeration c is needed: repeated components telescope correctly. -/
theorem clean_label_score {B : Type*} (c : ℕ → B) (last p : ℕ)
    (hp : p ≤ last) (D : ℕ → ℝ)
    (hD : ∀ l, l < last → D l = if p ≤ l then 1 else 0) (a : B) :
    labelScore c last D a = if a = c p then 1 else 0 := by
  classical
  unfold labelScore
  have hs : (∑ l ∈ Finset.range last, D l *
      ((if a = c l then (1 : ℝ) else 0) - (if a = c (l+1) then 1 else 0))) =
      ∑ l ∈ Finset.range last, if p ≤ l then
        (if a = c l then (1 : ℝ) else 0) - (if a = c (l+1) then 1 else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [hD l (Finset.mem_range.mp hl)]
    split_ifs <;> ring
  rw [hs]
  exact cutoff_telescoping (fun l => if a = c l then 1 else 0) last p hp

theorem mixedBR_indicator_forces_pure {B : Type*} [Fintype B]
    (q : B → ℝ) (hq : IsProbability q) (b : B) (w : B → ℝ)
    (hw : ∀ a, w a = if a = b then 1 else 0)
    (hBR : ∀ a, 0 < q a → ∀ d, w d ≤ w a) (a : B) :
    q a = if a = b then 1 else 0 := by
  classical
  have hzero : ∀ d, d ≠ b → q d = 0 := by
    intro d hd
    by_contra hn
    have hpos : 0 < q d := lt_of_le_of_ne (hq.1 d) (Ne.symm hn)
    have h := hBR d hpos b
    simp [hw, hd] at h
    norm_num at h
  have hsum : (∑ d, q d) = q b := by
    apply Finset.sum_eq_single b
    · intro d _ hd
      exact hzero d hd
    · simp
  have hone : q b = 1 := hsum.symm.trans hq.2
  by_cases hab : a = b
  · simpa [hab] using hone
  · simpa [hab] using hzero a hab

section Joint
variable {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
local instance : DecidableEq I := Classical.decEq I

def jointLaw (q : ∀ i, B i → ℝ) (a : ∀ i, B i) : ℝ := ∏ i, q i (a i)

theorem jointLaw_isProbability (q : ∀ i, B i → ℝ)
    (hq : ∀ i, IsProbability (q i)) : IsProbability (jointLaw q) := by
  constructor
  · intro a
    exact Finset.prod_nonneg (fun i _ => (hq i).1 (a i))
  · unfold jointLaw
    rw [← Fintype.prod_sum]
    simp only [(fun i => (hq i).2), Finset.prod_const_one]

/-- At a single common clean label every opponent is forced to the
corresponding coordinate of the same profile c p. -/
theorem clean_label_joint_law (c : ℕ → ∀ i, B i) (last p : ℕ)
    (hp : p ≤ last) (D : ℕ → ℝ)
    (hD : ∀ l, l < last → D l = if p ≤ l then 1 else 0)
    (q : ∀ i, B i → ℝ) (hq : ∀ i, IsProbability (q i))
    (hBR : ∀ i a, 0 < q i a → ∀ d,
      labelScore (fun l => c l i) last D d ≤ labelScore (fun l => c l i) last D a)
    (a : ∀ i, B i) :
    jointLaw q a = if a = c p then 1 else 0 := by
  classical
  have hq_pure (i : I) (b : B i) : q i b = if b = c p i then 1 else 0 :=
    mixedBR_indicator_forces_pure (q i) (hq i) (c p i)
      (labelScore (fun l => c l i) last D)
      (clean_label_score (fun l => c l i) last p hp D hD) (hBR i) b
  by_cases ha : a = c p
  · subst a
    simp [jointLaw, hq_pure]
  · rw [if_neg ha]
    have hex : ∃ i, a i ≠ c p i := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hq_pure, hi]

/-- Within each fixed label the law is a product, but the arbitrary
common label distribution is averaged after that product. -/
def labelMixture {L : Type*} [Fintype L] (w : L → ℝ)
    (q : ∀ l : L, ∀ i, B i → ℝ) : (∀ i, B i) → ℝ :=
  actionMeasure w (fun l => jointLaw (q l))

theorem labelMixture_isProbability {L : Type*} [Fintype L]
    (w : L → ℝ) (hw : IsProbability w) (q : ∀ l : L, ∀ i, B i → ℝ)
    (hq : ∀ l i, IsProbability (q l i)) : IsProbability (labelMixture w q) :=
  actionMeasure_isProbability hw (fun l => jointLaw_isProbability (q l) (hq l))

end Joint

/-- Changing arbitrary probability laws at bad labels can move the full
joint distribution by at most the total mass of those labels.  This makes
no purity, uniqueness or product restriction at bad labels. -/
theorem label_mixture_tv_le_bad_mass {L B : Type*} [Fintype L] [Fintype B]
    (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (q r : L → B → ℝ)
    (hq : ∀ l, IsProbability (q l)) (hr : ∀ l, IsProbability (r l))
    (bad : Finset L) (hclean : ∀ l, l ∉ bad → q l = r l) :
    tv (actionMeasure w q) (actionMeasure w r) ≤ ∑ l ∈ bad, w l := by
  classical
  have hcoord (a : B) : |actionMeasure w q a - actionMeasure w r a| ≤
      ∑ l, w l * |q l a - r l a| := by
    unfold actionMeasure
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ l, (w l*q l a-w l*r l a)| ≤ ∑ l, |w l*q l a-w l*r l a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l, w l * |q l a-r l a| := by
        apply Finset.sum_congr rfl
        intro l _
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw l)]
  have htv : tv (actionMeasure w q) (actionMeasure w r) ≤
      ∑ l, w l * tv (q l) (r l) := by
    unfold tv
    have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hcoord a)
    calc
      (∑ a, |actionMeasure w q a-actionMeasure w r a|)/2 ≤
          (∑ a, ∑ l, w l*|q l a-r l a|)/2 := by linarith
      _ = ∑ l, w l*((∑ a, |q l a-r l a|)/2) := by
        rw [Finset.sum_comm, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.mul_sum]
        ring
  refine htv.trans ?_
  calc
    (∑ l, w l * tv (q l) (r l)) ≤ ∑ l, if l ∈ bad then w l else 0 := by
      apply Finset.sum_le_sum
      intro l _
      split_ifs with hl
      · exact mul_le_of_le_one_right (hw l) (tv_le_one (hq l) (hr l))
      · rw [hclean l hl, tv_self, mul_zero]
    _ = ∑ l ∈ bad, w l := by simp

#print axioms clean_label_joint_law
#print axioms label_mixture_tv_le_bad_mass
end KM.OutputLabels
