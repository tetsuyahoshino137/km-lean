import Mathlib

/-!
# Finite probability vectors and total variation

Source: `260908main5.tex`, lines 74–81 and 830–842.
This file proves elementary finite-probability facts, independently of the
unformalized analytic and game-theoretic construction.
-/

namespace KM

open scoped BigOperators

variable {A : Type*} [Fintype A]

/-- A real-valued probability vector on a finite set. -/
def IsProbability (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

/-- Half the finite ℓ¹ distance, the manuscript's TV convention. -/
noncomputable def tv (p q : A → ℝ) : ℝ :=
  (∑ a, |p a - q a|) / 2

theorem tv_nonneg (p q : A → ℝ) : 0 ≤ tv p q := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_self (p : A → ℝ) : tv p p = 0 := by
  simp [tv]

theorem tv_symm (p q : A → ℝ) : tv p q = tv q p := by
  simp only [tv, abs_sub_comm]

theorem tv_triangle (p q r : A → ℝ) : tv p r ≤ tv p q + tv q r := by
  have h : (∑ a, |p a - r a|) ≤ (∑ a, |p a - q a|) + ∑ a, |q a - r a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => abs_sub_le (p a) (q a) (r a)
  unfold tv
  linarith

theorem tv_le_one {p q : A → ℝ} (hp : IsProbability p) (hq : IsProbability q) :
    tv p q ≤ 1 := by
  have h : (∑ a, |p a - q a|) ≤ 2 := by
    calc
      (∑ a, |p a - q a|) ≤ ∑ a, (p a + q a) := by
        apply Finset.sum_le_sum
        intro a _
        exact abs_le.mpr ⟨by linarith [hp.1 a, hq.1 a], by linarith [hq.1 a]⟩
      _ = 2 := by rw [Finset.sum_add_distrib, hp.2, hq.2]; norm_num
  unfold tv
  linarith

/-- A single coordinate's signed probability difference is bounded by TV. -/
theorem coordinate_sub_le_tv {p q : A → ℝ}
    (hp : IsProbability p) (hq : IsProbability q) (a : A) : p a - q a ≤ tv p q := by
  classical
  have hzero : (∑ b, (p b - q b)) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2]
    ring
  have hd := Finset.sum_erase_add Finset.univ (fun b => p b - q b) (Finset.mem_univ a)
  have habs := Finset.sum_erase_add Finset.univ (fun b => |p b - q b|) (Finset.mem_univ a)
  have hrest : -(∑ b ∈ Finset.univ.erase a, (p b - q b)) ≤
      ∑ b ∈ Finset.univ.erase a, |p b - q b| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun b _ => neg_le_abs (p b - q b)
  have ha := le_abs_self (p a - q a)
  unfold tv
  linarith

theorem coordinate_abs_sub_le_tv {p q : A → ℝ}
    (hp : IsProbability p) (hq : IsProbability q) (a : A) : |p a - q a| ≤ tv p q := by
  apply abs_le.mpr
  constructor
  · have h := coordinate_sub_le_tv hq hp a
    rw [tv_symm q p] at h
    linarith
  · exact coordinate_sub_le_tv hp hq a

theorem two_coordinates_le_one {p : A → ℝ} (hp : IsProbability p)
    {a b : A} (hab : a ≠ b) : p a + p b ≤ 1 := by
  classical
  have hb : p b ≤ ∑ c ∈ Finset.univ.erase a, p c := by
    apply Finset.single_le_sum (fun c _ => hp.1 c)
    simp [hab.symm]
  have hs := Finset.sum_erase_add Finset.univ p (Finset.mem_univ a)
  linarith [hp.2]

/-- The complete action distribution after adding an unnormalized action measure. -/
noncomputable def addedOutcome (p χ : A → ℝ) (Λ : ℝ) : A → ℝ :=
  fun a => (p a + χ a) / (1 + Λ)

theorem addedOutcome_isProbability {p χ : A → ℝ} {Λ : ℝ}
    (hp : IsProbability p) (hχ : ∀ a, 0 ≤ χ a)
    (hmass : (∑ a, χ a) = Λ) (hΛ : 0 ≤ Λ) :
    IsProbability (addedOutcome p χ Λ) := by
  constructor
  · intro a
    exact div_nonneg (add_nonneg (hp.1 a) (hχ a)) (by linarith)
  · unfold addedOutcome
    rw [← Finset.sum_div, Finset.sum_add_distrib, hp.2, hmass]
    exact div_self (by linarith)

/-- The added-state TV bound, valid also when the added mass is zero.
No normalized law `χ / Λ` or positive-mass case assumption is used. -/
theorem addedOutcome_tv_le {p χ : A → ℝ} {Λ : ℝ}
    (hp : IsProbability p) (hχ : ∀ a, 0 ≤ χ a)
    (hmass : (∑ a, χ a) = Λ) (hΛ : 0 ≤ Λ) :
    tv (addedOutcome p χ Λ) p ≤ Λ / (1 + Λ) := by
  have hden : 0 < 1 + Λ := by linarith
  have hpoint (a : A) :
      |addedOutcome p χ Λ a - p a| ≤ (χ a + Λ * p a) / (1 + Λ) := by
    have heq : addedOutcome p χ Λ a - p a = (χ a - Λ * p a) / (1 + Λ) := by
      unfold addedOutcome
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    exact abs_le.mpr ⟨by linarith [hχ a], by linarith [mul_nonneg hΛ (hp.1 a)]⟩
  have hsum : (∑ a, |addedOutcome p χ Λ a - p a|) ≤ (Λ + Λ) / (1 + Λ) := by
    calc
      (∑ a, |addedOutcome p χ Λ a - p a|) ≤ ∑ a, (χ a + Λ * p a) / (1 + Λ) :=
        Finset.sum_le_sum fun a _ => hpoint a
      _ = (Λ + Λ) / (1 + Λ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hp.2]
        simp
  unfold tv
  calc
    (∑ a, |addedOutcome p χ Λ a - p a|) / 2 ≤ ((Λ + Λ) / (1 + Λ)) / 2 := by linarith
    _ = Λ / (1 + Λ) := by ring

theorem added_mass_fraction_le {Λ : ℝ} (hΛ : 0 ≤ Λ) : Λ / (1 + Λ) ≤ Λ := by
  apply (div_le_iff₀ (by linarith : 0 < 1 + Λ)).mpr
  nlinarith [sq_nonneg Λ]

theorem addedOutcome_tv_le_mass {p χ : A → ℝ} {Λ : ℝ}
    (hp : IsProbability p) (hχ : ∀ a, 0 ≤ χ a)
    (hmass : (∑ a, χ a) = Λ) (hΛ : 0 ≤ Λ) :
    tv (addedOutcome p χ Λ) p ≤ Λ :=
  (addedOutcome_tv_le hp hχ hmass hΛ).trans (added_mass_fraction_le hΛ)

theorem added_measure_zero {χ : A → ℝ} (hχ : ∀ a, 0 ≤ χ a)
    (hmass : (∑ a, χ a) = 0) : χ = 0 := by
  funext a
  have hle : χ a ≤ ∑ b, χ b := Finset.single_le_sum (fun b _ => hχ b) (Finset.mem_univ a)
  have hz : χ a = 0 := by linarith [hχ a]
  exact hz

theorem addedOutcome_zero_mass {p χ : A → ℝ} (hχ : ∀ a, 0 ≤ χ a)
    (hmass : (∑ a, χ a) = 0) : addedOutcome p χ 0 = p := by
  rw [added_measure_zero hχ hmass]
  funext a
  simp [addedOutcome]

theorem continuous_tv_right {X : Type*} [TopologicalSpace X]
    (p : X → A → ℝ) (hp : Continuous p) (q : A → ℝ) :
    Continuous (fun x => tv (p x) q) := by
  unfold tv
  apply Continuous.div_const
  exact continuous_finset_sum _ fun a _ =>
    (((continuous_apply a).comp hp).sub continuous_const).abs

omit [Fintype A] in
/-- Continuity of the finite sum/product expression for an ex ante action
law. In the manuscript, each factor is a behavioral-strategy coordinate. -/
theorem continuous_finite_action_law {X S I : Type*} [TopologicalSpace X]
    [Fintype S] [Fintype I] (w : S → ℝ) (factor : S → I → A → X → ℝ)
    (hfactor : ∀ s i a, Continuous (factor s i a)) :
    Continuous (fun x a => ∑ s, w s * ∏ i, factor s i a x) := by
  apply continuous_pi
  intro a
  exact continuous_finset_sum _ fun s _ => continuous_const.mul
    (continuous_finset_prod _ fun i _ => hfactor s i a)

/-- Marginalizing a finite unnormalized state measure through stochastic actions. -/
noncomputable def actionMeasure {S : Type*} [Fintype S]
    (w : S → ℝ) (k : S → A → ℝ) : A → ℝ := fun a => ∑ s, w s * k s a

theorem actionMeasure_nonneg {S : Type*} [Fintype S]
    {w : S → ℝ} {k : S → A → ℝ}
    (hw : ∀ s, 0 ≤ w s) (hk : ∀ s, IsProbability (k s)) :
    ∀ a, 0 ≤ actionMeasure w k a := by
  intro a
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hw s) ((hk s).1 a)

theorem actionMeasure_mass {S : Type*} [Fintype S]
    (w : S → ℝ) {k : S → A → ℝ} (hk : ∀ s, IsProbability (k s)) :
    (∑ a, actionMeasure w k a) = ∑ s, w s := by
  unfold actionMeasure
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum, (hk s).2, mul_one]

theorem actionMeasure_isProbability {S : Type*} [Fintype S]
    {w : S → ℝ} {k : S → A → ℝ}
    (hw : IsProbability w) (hk : ∀ s, IsProbability (k s)) :
    IsProbability (actionMeasure w k) :=
  ⟨actionMeasure_nonneg hw.1 hk, (actionMeasure_mass w hk).trans hw.2⟩

omit [Fintype A] in
/-- Whole-state decomposition is an identity of finite sums over the disjoint
union of original and added states, rather than an assumed mixture formula.
Any partition of a finite state space can be represented by these two subtypes. -/
theorem full_action_decomposition {S T : Type*} [Fintype S] [Fintype T]
    (w : S → ℝ) (v : T → ℝ) (k : S → A → ℝ) (l : T → A → ℝ) (Λ : ℝ) :
    actionMeasure (fun s : S ⊕ T => Sum.elim w v s / (1 + Λ)) (Sum.elim k l) =
      addedOutcome (actionMeasure w k) (actionMeasure v l) Λ := by
  funext a
  simp only [actionMeasure, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    addedOutcome, div_mul_eq_mul_div, ← Finset.sum_div]

/-- The full action law and its TV error, with all masses obtained from the
state weights. This theorem includes zero added mass. -/
theorem full_action_tv_le {S T : Type*} [Fintype S] [Fintype T]
    {w : S → ℝ} {v : T → ℝ} {k : S → A → ℝ} {l : T → A → ℝ} {Λ : ℝ}
    (hw : IsProbability w) (hv : ∀ s, 0 ≤ v s) (hmass : (∑ s, v s) = Λ)
    (hk : ∀ s, IsProbability (k s)) (hl : ∀ s, IsProbability (l s)) :
    tv (actionMeasure (fun s : S ⊕ T => Sum.elim w v s / (1 + Λ)) (Sum.elim k l))
      (actionMeasure w k) ≤ Λ / (1 + Λ) := by
  rw [full_action_decomposition]
  apply addedOutcome_tv_le (actionMeasure_isProbability hw hk)
    (actionMeasure_nonneg hv hl) ((actionMeasure_mass v hl).trans hmass)
  rw [← hmass]
  exact Finset.sum_nonneg fun s _ => hv s

end KM
