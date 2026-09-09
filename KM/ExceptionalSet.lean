import KM.PolynomialNull

/-!
# The row-labelled exceptional set of 260908main5.tex

The definitions in this file follow `eq:row_list` and `eq:exceptional_set`
(source lines 981–1007), including rectangular payoff matrices, distinct row
labels, and omission of the zero polynomial.  Reordering selected rows can
repeat a zero set but cannot change the union.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace KM.Geometry

abbrev PayoffMatrix (m k : ℕ) := Fin m → Fin k → ℝ
abbrev PayoffVariable (m k : ℕ) := Fin m × Fin k
abbrev PayoffPolynomial (m k : ℕ) := MvPolynomial (PayoffVariable m k) ℝ

/-- Comparison labels contain exactly one ordered representative of each
unordered pair of distinct action labels. -/
abbrev ComparisonLabel (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

/-- Coordinate rows, payoff-comparison rows, and the all-ones row. -/
abbrev RowLabel (m k : ℕ) := Fin k ⊕ (ComparisonLabel m ⊕ Unit)

/-- An ordered selection of `k` distinct labels from the rectangular row list.
The source's fixed row ordering selects one representative of each such
selection; including all orderings leaves the exceptional union unchanged. -/
abbrev RowSelection (m k : ℕ) := Fin k ↪ RowLabel m k

def polynomialRow {m k : ℕ} : RowLabel m k → Fin k → PayoffPolynomial m k
  | Sum.inl c, j => if c = j then 1 else 0
  | Sum.inr (Sum.inl p), j => MvPolynomial.X (p.1.1, j) - MvPolynomial.X (p.1.2, j)
  | Sum.inr (Sum.inr _), _ => 1

def evaluatedRow {m k : ℕ} (G : PayoffMatrix m k) : RowLabel m k → Fin k → ℝ
  | Sum.inl c, j => if c = j then 1 else 0
  | Sum.inr (Sum.inl p), j => G p.1.1 j - G p.1.2 j
  | Sum.inr (Sum.inr _), _ => 1

def determinantPolynomial {m k : ℕ} (s : RowSelection m k) : PayoffPolynomial m k :=
  Matrix.det (fun i j => polynomialRow (s i) j)

def reorderedSelection {m k : ℕ} (s : RowSelection m k) (τ : Equiv.Perm (Fin k)) :
    RowSelection m k := τ.toEmbedding.trans s

/-- Enumerating a selected label set in a different order changes only the
determinant's sign.  Thus listing all orders makes only redundant exclusions. -/
theorem determinantPolynomial_reorder {m k : ℕ} (s : RowSelection m k)
    (τ : Equiv.Perm (Fin k)) :
    determinantPolynomial (reorderedSelection s τ) =
      ((τ.sign : ℤ) : PayoffPolynomial m k) * determinantPolynomial s := by
  exact Matrix.det_permute τ (fun i j => polynomialRow (s i) j)

theorem retained_reorder_iff {m k : ℕ} (s : RowSelection m k)
    (τ : Equiv.Perm (Fin k)) :
    determinantPolynomial (reorderedSelection s τ) ≠ 0 ↔ determinantPolynomial s ≠ 0 := by
  rw [determinantPolynomial_reorder]
  simp

def polynomialValue {m k : ℕ} (G : PayoffMatrix m k) (p : PayoffPolynomial m k) : ℝ :=
  MvPolynomial.eval (fun ac => G ac.1 ac.2) p

/-- Exact local exceptional set, with identically zero determinant polynomials
omitted explicitly, rather than ruled out by an assumption on the game. -/
def exceptionalSet (m k : ℕ) : Set (PayoffMatrix m k) :=
  {G | ∃ s : RowSelection m k,
    determinantPolynomial s ≠ 0 ∧ polynomialValue G (determinantPolynomial s) = 0}

/-- The explicitly included pure unilateral ties for one player's table. -/
def pureTieSet (m k : ℕ) : Set (PayoffMatrix m k) :=
  {G | ∃ a b : Fin m, a ≠ b ∧ ∃ c : Fin k, G a c = G b c}

@[simp] theorem polynomialValue_row {m k : ℕ} (G : PayoffMatrix m k)
    (r : RowLabel m k) (c : Fin k) :
    polynomialValue G (polynomialRow r c) = evaluatedRow G r c := by
  rcases r with c' | (p | u)
  · simp [polynomialValue, polynomialRow, evaluatedRow]
  · simp [polynomialValue, polynomialRow, evaluatedRow]
  · simp [polynomialValue, polynomialRow, evaluatedRow]

theorem polynomialValue_determinant {m k : ℕ} (G : PayoffMatrix m k)
    (s : RowSelection m k) :
    polynomialValue G (determinantPolynomial s) =
      Matrix.det (fun i j => evaluatedRow G (s i) j) := by
  change (MvPolynomial.eval (fun ac => G ac.1 ac.2))
    (Matrix.det (fun i j => polynomialRow (s i) j)) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact polynomialValue_row G (s i) j

theorem mem_exceptionalSet_iff {m k : ℕ} (G : PayoffMatrix m k) :
    G ∈ exceptionalSet m k ↔ ∃ s : RowSelection m k,
      determinantPolynomial s ≠ 0 ∧ polynomialValue G (determinantPolynomial s) = 0 :=
  Iff.rfl

theorem not_mem_exceptionalSet_iff {m k : ℕ} (G : PayoffMatrix m k) :
    G ∉ exceptionalSet m k ↔ ∀ s : RowSelection m k,
      determinantPolynomial s ≠ 0 → polynomialValue G (determinantPolynomial s) ≠ 0 := by
  simp only [exceptionalSet, Set.mem_setOf_eq, not_exists, not_and]

/-- Step 2's essential implication: a selected determinant vanishing at a
generic table must have been the zero polynomial. -/
theorem determinant_eq_zero_of_vanishes {m k : ℕ} {G : PayoffMatrix m k}
    (hG : G ∉ exceptionalSet m k) (s : RowSelection m k)
    (hs : polynomialValue G (determinantPolynomial s) = 0) :
    determinantPolynomial s = 0 := by
  by_contra h
  exact hG ⟨s, h, hs⟩

theorem identically_zero_not_retained {m k : ℕ} (s : RowSelection m k)
    (hs : determinantPolynomial s = 0) :
    ¬ determinantPolynomial s ≠ 0 := by
  exact not_not_intro hs

theorem polynomialValue_zero {m k : ℕ} (G : PayoffMatrix m k) :
    polynomialValue G (0 : PayoffPolynomial m k) = 0 := by
  simp [polynomialValue]

theorem vanished_generic_determinant_vanishes_everywhere {m k : ℕ}
    {G : PayoffMatrix m k} (hG : G ∉ exceptionalSet m k)
    (s : RowSelection m k) (hs : polynomialValue G (determinantPolynomial s) = 0)
    (H : PayoffMatrix m k) : polynomialValue H (determinantPolynomial s) = 0 := by
  rw [determinant_eq_zero_of_vanishes hG s hs]
  exact polynomialValue_zero H

/-- A polynomial family parametrized by finitely many row selections. -/
theorem finite_determinant_family (m k : ℕ) :
    (Set.range (@determinantPolynomial m k)).Finite := Set.finite_range _

theorem exceptionalSet_eq_iUnion (m k : ℕ) :
    exceptionalSet m k = ⋃ s : RowSelection m k,
      ⋃ (_ : determinantPolynomial s ≠ 0),
        {G | polynomialValue G (determinantPolynomial s) = 0} := by
  ext G
  simp [exceptionalSet]

theorem polynomialValue_continuous {m k : ℕ} (p : PayoffPolynomial m k) :
    Continuous (fun G : PayoffMatrix m k => polynomialValue G p) := by
  exact p.continuous_eval.comp (by fun_prop)

/-- Nonzero formal polynomials are not identically zero functions on the real
payoff space; thus the retained algebraic zero sets are proper. -/
theorem exists_polynomialValue_ne_zero {m k : ℕ} (p : PayoffPolynomial m k)
    (hp : p ≠ 0) : ∃ G : PayoffMatrix m k, polynomialValue G p ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro x
  simpa [polynomialValue] using h (fun a c => x (a, c))

theorem isClosed_exceptionalSet (m k : ℕ) : IsClosed (exceptionalSet m k) := by
  rw [exceptionalSet_eq_iUnion]
  apply isClosed_iUnion_of_finite
  intro s
  apply isClosed_iUnion_of_finite
  intro hs
  exact isClosed_eq (polynomialValue_continuous _) continuous_const

theorem isOpen_genericSet (m k : ℕ) : IsOpen (exceptionalSet m k)ᶜ :=
  (isClosed_exceptionalSet m k).isOpen_compl

/-- This is explicitly a conditional finite-union reduction.  It does not
claim the nonzero-polynomial zero-set theorem has been proved. -/
theorem exceptionalSet_null_of_polynomial_null {m k : ℕ}
    (hpoly : ∀ p : PayoffPolynomial m k, p ≠ 0 →
      volume {G : PayoffMatrix m k | polynomialValue G p = 0} = 0) :
    volume (exceptionalSet m k) = 0 := by
  rw [exceptionalSet_eq_iUnion]
  exact measure_iUnion_null fun s => measure_iUnion_null fun hs => hpoly _ hs

/-- The manuscript's local exceptional set is Lebesgue null, with the
nonzero-polynomial zero-set theorem proved in `KM.PolynomialNull`. -/
theorem exceptionalSet_null (m k : ℕ) : volume (exceptionalSet m k) = 0 := by
  apply exceptionalSet_null_of_polynomial_null
  intro p hp
  exact mvPolynomial_payoff_zero_set_null p hp

end KM.Geometry
