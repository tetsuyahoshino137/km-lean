import KM.Gate

/-! The functional approximation step of the actuator. Expressions contain
only affine arithmetic and clipped affine gates; no multiplication gate
or arbitrary continuous function is hidden in the syntax. -/
noncomputable section
namespace KM.Circuit
open scoped NNReal Topology

inductive Expr (P : Type*) where
  | const : ℝ → Expr P
  | input : P → Expr P
  | add : Expr P → Expr P → Expr P
  | scale : ℝ → Expr P → Expr P
  | clip : Expr P → Expr P

def Expr.eval {P : Type*} : Expr P → (P → ℝ) → ℝ
  | .const a, _ => a
  | .input p, x => x p
  | .add e f, x => e.eval x + f.eval x
  | .scale a e, x => a * e.eval x
  | .clip e, x => clip01 (e.eval x)

theorem Expr.continuous {P : Type*} (e : Expr P) : Continuous e.eval := by
  induction e with
  | const a => exact continuous_const
  | input p => exact continuous_apply p
  | add e f he hf => exact he.add hf
  | scale a e he => exact continuous_const.mul he
  | clip e he => exact continuous_const.max (he.min continuous_const)

theorem Expr.exists_lipschitz {P : Type*} [Fintype P] (e : Expr P) :
    ∃ L : ℝ≥0, LipschitzWith L e.eval := by
  induction e with
  | const a => exact ⟨0, LipschitzWith.const a⟩
  | input p => exact ⟨1, LipschitzWith.eval p⟩
  | add e f he hf =>
      obtain ⟨K, hK⟩ := he
      obtain ⟨L, hL⟩ := hf
      exact ⟨K+L, hK.add hL⟩
  | scale a e he =>
      obtain ⟨L, hL⟩ := he
      refine ⟨‖a‖₊*L, LipschitzWith.of_dist_le_mul ?_⟩
      intro x y
      simpa only [Expr.eval, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul,
        coe_nnnorm, Real.norm_eq_abs, mul_assoc] using
        mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) (abs_nonneg a)
  | clip e he =>
      obtain ⟨L, hL⟩ := he
      exact ⟨L, (hL.min_const 1).const_max 0⟩

theorem rescaled_clip_eq_positive_part {a R : ℝ} (hR : 0 < R) (ha : a ≤ R) :
    R * clip01 (a/R) = max 0 a := by
  have hquot : a/R ≤ 1 := (div_le_one hR).mpr ha
  by_cases ha0 : a ≤ 0
  · simp [clip01, min_eq_left hquot,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg ha0 hR.le), max_eq_left ha0]
  · have ha0' : 0 ≤ a := le_of_not_ge ha0
    rw [clip01, min_eq_left hquot, max_eq_right (div_nonneg ha0' hR.le),
      max_eq_right ha0']
    field_simp

variable {P : Type*} [Fintype P] (S : Set (P → ℝ)) [CompactSpace S]

def realizable : Set C(S, ℝ) := {f | ∃ e : Expr P, ∀ x : S, e.eval x.val = f x}

theorem realizable_const (a : ℝ) : ContinuousMap.const S a ∈ realizable S :=
  ⟨.const a, fun _ => rfl⟩

theorem realizable_neg {f : C(S, ℝ)} (hf : f ∈ realizable S) : -f ∈ realizable S := by
  obtain ⟨e, he⟩ := hf
  exact ⟨.scale (-1) e, fun x => by simp [Expr.eval, he x]⟩

theorem realizable_sup {f g : C(S, ℝ)} (hf : f ∈ realizable S)
    (hg : g ∈ realizable S) : f ⊔ g ∈ realizable S := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨d, hd⟩ := hg
  let R : ℝ := 1+‖f‖+‖g‖
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨.add d (.scale R (.clip (.scale (1/R) (.add e (.scale (-1) d))))), ?_⟩
  intro x
  have hbound : f x-g x ≤ R := by
    have hf' := ContinuousMap.apply_le_norm f x
    have hg' := ContinuousMap.neg_norm_le_apply g x
    dsimp [R]
    linarith
  simp only [Expr.eval, he x, hd x, neg_one_mul, ← sub_eq_add_neg, one_div_mul_eq_div]
  rw [rescaled_clip_eq_positive_part hR hbound]
  change g x+max 0 (f x-g x) = max (f x) (g x)
  by_cases h : f x ≤ g x
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right h, add_zero]
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h)), max_eq_left (le_of_not_ge h)]
    ring

theorem realizable_inf {f g : C(S, ℝ)} (hf : f ∈ realizable S)
    (hg : g ∈ realizable S) : f ⊓ g ∈ realizable S := by
  convert realizable_neg S (realizable_sup S (realizable_neg S hf) (realizable_neg S hg)) using 1
  ext x
  change min (f x) (g x) = -max (-f x) (-g x)
  by_cases h : f x ≤ g x
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right (le_of_not_ge h), max_eq_right (neg_le_neg (le_of_not_ge h)), neg_neg]

theorem realizable_separates : (realizable S).SeparatesPointsStrongly := by
  intro v x y
  by_cases hxy : x = y
  · subst y
    exact ⟨ContinuousMap.const S (v x), realizable_const S _, rfl, rfl⟩
  have hcoord : ∃ p, x.val p ≠ y.val p := by
    by_contra! h
    exact hxy (Subtype.ext (funext h))
  obtain ⟨p, hp⟩ := hcoord
  let a := (v x-v y)/(x.val p-y.val p)
  let e : Expr P := .add (.const (v y)) (.scale a (.add (.input p) (.const (-y.val p))))
  let f : C(S, ℝ) := ⟨fun z => e.eval z.val, e.continuous.comp continuous_subtype_val⟩
  refine ⟨f, ⟨e, fun _ => rfl⟩, ?_, ?_⟩
  · change v y+a*(x.val p+-y.val p) = v x
    dsimp [a]
    rw [← sub_eq_add_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr hp)]
    ring
  · change v y+a*(y.val p+-y.val p) = v y
    ring

/-- A finite affine/clip expression uniformly approximates a continuous
function on any compact strategy domain. This uses the lattice proof of
Stone–Weierstrass, replacing the manuscript's Bernstein-polynomial route. -/
theorem exists_expression_uniform (f : C(S, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : Expr P, ∀ x : S, |e.eval x.val-f x| < ε := by
  have hdense := ContinuousMap.sublattice_closure_eq_top (realizable S)
    ⟨ContinuousMap.const S 0, realizable_const S 0⟩
    (fun f hf g hg => realizable_inf S hf hg)
    (fun f hf g hg => realizable_sup S hf hg) (realizable_separates S)
  have hmem : f ∈ closure (realizable S) := by rw [hdense]; trivial
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨e, he⟩ := hg
  refine ⟨e, fun x => ?_⟩
  rw [he x]
  have hpoint := (ContinuousMap.dist_lt_iff hε).mp hdist x
  simpa only [Real.dist_eq, abs_sub_comm] using hpoint

#print axioms exists_expression_uniform

theorem clip01_fixed {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) : clip01 a = a := by
  simp [clip01, min_eq_left ha.2, max_eq_right ha.1]

theorem clip01_bounds (a : ℝ) : 0 ≤ clip01 a ∧ clip01 a ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clip01_error_le {a b : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) :
    |clip01 a-b| ≤ |a-b| := by
  have h : LipschitzWith 1 clip01 :=
    (LipschitzWith.id.min_const 1).const_max 0
  simpa only [Real.dist_eq, clip01_fixed hb, NNReal.coe_one, one_mul] using h.dist_le_mul a b

/-- The output is clipped to [0,1]. The entire finite expression and its
Lipschitz bound are selected before the input precision. The perturbed input
need not itself belong to the strategy simplex. -/
theorem exists_robust_expression (f : C(S, ℝ))
    (hbound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : Expr P, ∃ L : ℝ≥0,
      LipschitzWith L e.eval ∧
      (∀ y, 0 ≤ e.eval y ∧ e.eval y ≤ 1) ∧
      (∀ x : S, |e.eval x.val-f x| < ε/2) ∧
      ∃ Q : ℕ, 0 < Q ∧ ∀ x : S, ∀ y : P → ℝ,
        ‖y-x.val‖ ≤ 1/(Q : ℝ) → |e.eval y-f x| < ε := by
  obtain ⟨e, he⟩ := exists_expression_uniform S f (half_pos hε)
  let d : Expr P := .clip e
  have hd (x : S) : |d.eval x.val-f x| < ε/2 :=
    (clip01_error_le (hbound x)).trans_lt (he x)
  obtain ⟨L, hL⟩ := d.exists_lipschitz
  refine ⟨d, L, hL, fun y => clip01_bounds _, hd, ?_⟩
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max 1 (2*(L : ℝ)/ε))
  have hQ0 : (0 : ℝ) < Q := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hQ)
  have hQL : 2*(L : ℝ)/ε < Q := (le_max_right _ _).trans_lt hQ
  have hsmall : (L : ℝ)/(Q : ℝ) < ε/2 := by
    have hmul := (div_lt_iff₀ hε).mp hQL
    apply (div_lt_iff₀ hQ0).mpr
    nlinarith
  refine ⟨Q, by exact_mod_cast hQ0, ?_⟩
  intro x y hxy
  have hinput : |d.eval y-d.eval x.val| ≤ (L : ℝ)/(Q : ℝ) := by
    have hl := hL.dist_le_mul y x.val
    rw [Real.dist_eq, dist_eq_norm] at hl
    exact hl.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hxy L.coe_nonneg)
  calc
    |d.eval y-f x| ≤ |d.eval y-d.eval x.val|+|d.eval x.val-f x| := abs_sub_le _ _ _
    _ < ε/2+ε/2 := add_lt_add (hinput.trans_lt hsmall) (hd x)
    _ = ε := by ring

/-- Local gate-equilibrium evaluation of a finite expression tree.
Arithmetic nodes are affine reads, and each clip node has the actual
controller/output best-response conditions of `eq:gate`. -/
inductive GateEvaluation {P : Type*} (x : P → ℝ) : Expr P → ℝ → Prop where
  | const (a) : GateEvaluation x (.const a) a
  | input (p) : GateEvaluation x (.input p) (x p)
  | add {e f a b} : GateEvaluation x e a → GateEvaluation x f b →
      GateEvaluation x (.add e f) (a+b)
  | scale {e a} (c) : GateEvaluation x e a → GateEvaluation x (.scale c e) (c*a)
  | clip {e a y z} : GateEvaluation x e a →
      BinaryBestResponse y (a-z) → BinaryBestResponse z (y-1/2) →
      GateEvaluation x (.clip e) z

theorem every_gate_evaluation_eq {P : Type*} {x : P → ℝ} {e : Expr P} {a : ℝ}
    (h : GateEvaluation x e a) : a = e.eval x := by
  induction h with
  | const a => rfl
  | input p => rfl
  | add he hf ihe ihf => simp only [Expr.eval, ihe, ihf]
  | scale c he ih => simp only [Expr.eval, ih]
  | clip he hR hC ih => simpa only [Expr.eval, ih] using gate_output_eq_clip hR hC

#print axioms exists_robust_expression
#print axioms every_gate_evaluation_eq
end KM.Circuit
