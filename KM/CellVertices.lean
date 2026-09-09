import KM.RowBasis

/-! Complete vertex characterization and convex-hull representation of weak
sign cells, `lem:isotopy` 1249–1251 and `lem:polytope_hull`. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

abbrev ActiveRow {m k : ℕ} (H : PayoffMatrix m k) (q : Fin k → ℝ) :=
  {r : RowLabel m k // dotProduct (evaluatedRow H r) q = 0}

/-- Every extreme point is a nonsingular candidate.  The row subsystem is
selected from the actual active row labels, with no rank assumption. -/
theorem extreme_eq_candidate {m n : ℕ} (H : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) {q : Fin (n + 1) → ℝ}
    (hq : q ∈ (weakSignCell H s).extremePoints ℝ) :
    ∃ B : NonsingularCandidate H, q = affineCandidate H B.val 0 := by
  let rows : ActiveRow H q → Fin (n + 1) → ℝ := fun r => evaluatedRow H r.val
  have htotal : ∀ u : Fin (n + 1) → ℝ, (∑ c, u c) = 0 →
      (∀ r, dotProduct (rows r) u = 0) → u = 0 := by
    intro u hsum hu
    exact extreme_active_direction_eq_zero H s hq u hsum (fun r hr => hu ⟨r, hr⟩)
  obtain ⟨a, ha⟩ := normalized_row_basis_exists rows q hq.1.1.2 (fun r => r.property) htotal
  let B : Fin n → RowLabel m (n + 1) := fun i => (a i).val
  have hdet : (candidateMatrix H B).det ≠ 0 := ha
  refine ⟨⟨B, hdet⟩, ?_⟩
  apply affineCandidate_unique H B 0 hdet q hq.1.1.2
  intro i
  simpa only [perturbTable_zero] using (a i).property

theorem weakSignCell_extremePoints_finite {m n : ℕ} (H : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) :
    ((weakSignCell H s).extremePoints ℝ).Finite := by
  apply (Set.finite_range (fun B : NonsingularCandidate H => affineCandidate H B.val 0)).subset
  intro q hq
  obtain ⟨B, hB⟩ := extreme_eq_candidate H s hq
  exact ⟨B, hB.symm⟩

/-- A weak sign cell is the convex hull of its finitely many actual extreme
points.  Krein–Milman plus closedness of a finite convex hull gives the exact
finite-dimensional statement needed by the manuscript. -/
theorem weakSignCell_convexHull_extremePoints {m n : ℕ} (H : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) :
    convexHull ℝ ((weakSignCell H s).extremePoints ℝ) = weakSignCell H s := by
  have h := closure_convexHull_extremePoints (weakSignCell_compact H s) (weakSignCell_convex H s)
  rwa [(weakSignCell_extremePoints_finite H s).isClosed_convexHull.closure_eq] at h

#print axioms extreme_eq_candidate
#print axioms weakSignCell_convexHull_extremePoints

end KM.Geometry
