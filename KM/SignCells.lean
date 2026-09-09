import KM.CandidatePersistence

/-! Closed sign cells, `lem:isotopy` Step 3 (1247–1253).
The source's sign patterns are encoded by `AdmissibleSignPattern`; the
normalization row has its forced positive sign.  The weak-inequality formula
also makes sense for other patterns, and the algebraic results are stronger
in allowing these; only admissible patterns represent the manuscript's cells.
-/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

def weakSignConstraint : SignType → ℝ → Prop
  | .neg, x => x ≤ 0
  | .zero, x => x = 0
  | .pos, x => 0 ≤ x

def AdmissibleSignPattern {m k : ℕ} (s : RowLabel m k → SignType) : Prop :=
  (∀ c, s (Sum.inl c) ≠ .neg) ∧ s (Sum.inr (Sum.inr ())) = .pos

def strictSignCell {m k : ℕ} (H : PayoffMatrix m k) (s : RowLabel m k → SignType) :
    Set (Fin k → ℝ) :=
  {q | IsSimplexPoint q ∧ ∀ r, SignType.sign (dotProduct (evaluatedRow H r) q) = s r}

def weakSignCell {m k : ℕ} (H : PayoffMatrix m k) (s : RowLabel m k → SignType) :
    Set (Fin k → ℝ) :=
  {q | IsSimplexPoint q ∧ ∀ r, weakSignConstraint (s r) (dotProduct (evaluatedRow H r) q)}

theorem weakSignConstraint_combination (s : SignType) {x y a b : ℝ}
    (hx : weakSignConstraint s x) (hy : weakSignConstraint s y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : weakSignConstraint s (a * x + b * y) := by
  cases s with
  | neg =>
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy)
  | zero =>
    simp only [weakSignConstraint] at *
    simp [hx, hy]
  | pos =>
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem weakSignConstraint_zero_left (s : SignType) {x y a b : ℝ}
    (hx : weakSignConstraint s x) (hy : weakSignConstraint s y)
    (ha : 0 < a) (hb : 0 < b) (hzero : a * x + b * y = 0) : x = 0 := by
  cases s with
  | neg =>
    have hax := mul_nonpos_of_nonneg_of_nonpos ha.le hx
    have hby := mul_nonpos_of_nonneg_of_nonpos hb.le hy
    have h : a * x = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_left ha.ne'
  | zero => exact hx
  | pos =>
    have hax := mul_nonneg ha.le hx
    have hby := mul_nonneg hb.le hy
    have h : a * x = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_left ha.ne'

theorem weakSignConstraint_of_sign_eq {s : SignType} {x : ℝ}
    (h : SignType.sign x = s) : weakSignConstraint s x := by
  cases s with
  | neg => exact (sign_eq_neg_one_iff.mp h).le
  | zero => exact sign_eq_zero_iff.mp h
  | pos => exact (sign_eq_one_iff.mp h).le

theorem strictSignConstraint_combination (s : SignType) {x y a b : ℝ}
    (hx : weakSignConstraint s x) (hy : SignType.sign y = s)
    (ha : 0 < a) (hb : 0 < b) : SignType.sign (a * x + b * y) = s := by
  cases s with
  | neg => exact sign_neg (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos ha.le hx) (mul_neg_of_pos_of_neg hb (sign_eq_neg_one_iff.mp hy)))
  | zero =>
    have hy0 : y = 0 := sign_eq_zero_iff.mp hy
    simp [show x = 0 from hx, hy0]
  | pos => exact sign_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg ha.le hx) (mul_pos hb (sign_eq_one_iff.mp hy)))

theorem strictSignCell_subset_weak {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) : strictSignCell H s ⊆ weakSignCell H s := by
  intro q hq
  exact ⟨hq.1, fun r => weakSignConstraint_of_sign_eq (hq.2 r)⟩

theorem weakSignCell_convex {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) : Convex ℝ (weakSignCell H s) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact convex_stdSimplex ℝ (Fin k) hx.1 hy.1 ha hb hab
  · intro r
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact weakSignConstraint_combination (s r) (hx.2 r) (hy.2 r) ha hb

theorem weakSignCell_closed {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) : IsClosed (weakSignCell H s) := by
  have heq : weakSignCell H s = stdSimplex ℝ (Fin k) ∩
      ⋂ r, {q : Fin k → ℝ | weakSignConstraint (s r) (dotProduct (evaluatedRow H r) q)} := by
    ext q
    simp only [weakSignCell, stdSimplex, IsSimplexPoint, Set.mem_setOf_eq,
      Set.mem_inter_iff, Set.mem_iInter]
  rw [heq]
  apply IsClosed.inter (isCompact_stdSimplex (Fin k)).isClosed
  apply isClosed_iInter
  intro r
  have hc : Continuous (fun q : Fin k → ℝ => dotProduct (evaluatedRow H r) q) := by
    fun_prop
  cases s r with
  | neg => exact isClosed_le hc continuous_const
  | zero => exact isClosed_eq hc continuous_const
  | pos => exact isClosed_le continuous_const hc

theorem weakSignCell_compact {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) : IsCompact (weakSignCell H s) := by
  exact (isCompact_stdSimplex (Fin k)).of_isClosed_subset (weakSignCell_closed H s)
    (fun _ h => h.1)

theorem openSegment_subset_strictSignCell {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) {x y : Fin k → ℝ}
    (hx : x ∈ weakSignCell H s) (hy : y ∈ strictSignCell H s) :
    openSegment ℝ x y ⊆ strictSignCell H s := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  constructor
  · exact convex_stdSimplex ℝ (Fin k) hx.1 hy.1 ha.le hb.le hab
  · intro r
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact strictSignConstraint_combination (s r) (hx.2 r) (hy.2 r) ha hb

/-- For every nonempty exact-sign cell, weakening its inequalities gives
exactly its closure, as asserted at source line 1251. -/
theorem closure_strictSignCell_eq_weak {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) (hnonempty : (strictSignCell H s).Nonempty) :
    closure (strictSignCell H s) = weakSignCell H s := by
  apply Set.Subset.antisymm
  · exact closure_minimal (strictSignCell_subset_weak H s) (weakSignCell_closed H s)
  · intro x hx
    obtain ⟨y, hy⟩ := hnonempty
    apply closure_mono (openSegment_subset_strictSignCell H s hx hy)
    exact segment_subset_closure_openSegment (left_mem_segment ℝ x y)

/-- Every feasible nonsingular candidate is an extreme point of the weak
cell. The converse is proved in `KM.CellVertices`. -/
theorem feasible_candidate_extreme {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : NonsingularCandidate G) (e : Fin m → ℝ)
    (s : RowLabel m (n + 1) → SignType)
    (hfeasible : affineCandidate G B.val e ∈ weakSignCell (perturbTable G e) s) :
    affineCandidate G B.val e ∈ (weakSignCell (perturbTable G e) s).extremePoints ℝ := by
  refine ⟨hfeasible, ?_⟩
  intro x hx y hy hsegment
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hsegment
  apply affineCandidate_unique G B.val e B.property x hx.1.2
  intro i
  apply weakSignConstraint_zero_left (s (B.val i)) (hx.2 (B.val i)) (hy.2 (B.val i)) ha hb
  calc
    a * dotProduct (evaluatedRow (perturbTable G e) (B.val i)) x +
        b * dotProduct (evaluatedRow (perturbTable G e) (B.val i)) y =
      dotProduct (evaluatedRow (perturbTable G e) (B.val i)) (a • x + b • y) := by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    _ = dotProduct (evaluatedRow (perturbTable G e) (B.val i))
      (affineCandidate G B.val e) := by rw [heq]
    _ = 0 := affineCandidate_active G B.val e B.property i

#print axioms feasible_candidate_extreme

end KM.Geometry
