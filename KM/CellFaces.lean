import KM.CellStability

/-! Common faces and preservation of the complete weak-cell inclusion relation.
These statements concern the particular finite sign arrangement in the manuscript;
they do not assume a polytopal-complex structure. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

def signIntersection (s t : SignType) : SignType := if s = t then s else .zero

theorem weakSignConstraint_intersection (s t : SignType) (x : ℝ) :
    weakSignConstraint (signIntersection s t) x ↔
      weakSignConstraint s x ∧ weakSignConstraint t x := by
  cases s <;> cases t <;> simp [signIntersection, weakSignConstraint] <;> grind

theorem weakSignCell_inter {m k : ℕ} (H : PayoffMatrix m k)
    (s t : RowLabel m k → SignType) :
    weakSignCell H s ∩ weakSignCell H t =
      weakSignCell H (fun r => signIntersection (s r) (t r)) := by
  ext q
  simp only [weakSignCell, Set.mem_inter_iff, Set.mem_setOf_eq,
    weakSignConstraint_intersection]
  constructor
  · rintro ⟨⟨hq, hs⟩, ⟨_, ht⟩⟩
    exact ⟨hq, fun r => ⟨hs r, ht r⟩⟩
  · rintro ⟨hq, h⟩
    exact ⟨⟨hq, fun r => (h r).1⟩, ⟨hq, fun r => (h r).2⟩⟩

/-- The intersection of any two weak sign cells is a face of either cell.
Here a face means a convex extreme subset, the actual Mathlib definitions. -/
theorem weakSignCell_inter_isExtreme {m k : ℕ} (H : PayoffMatrix m k)
    (s t : RowLabel m k → SignType) :
    IsExtreme ℝ (weakSignCell H s) (weakSignCell H s ∩ weakSignCell H t) := by
  refine ⟨Set.inter_subset_left, ?_⟩
  intro x hx y hy z hz hsegment
  refine ⟨hx, hx.1, ?_⟩
  intro r
  by_cases heq : s r = t r
  · simpa only [← heq] using hx.2 r
  · have hz0 : dotProduct (evaluatedRow H r) z = 0 := by
      have h := (weakSignConstraint_intersection (s r) (t r)
        (dotProduct (evaluatedRow H r) z)).mpr ⟨hz.1.2 r, hz.2.2 r⟩
      simpa [signIntersection, heq, weakSignConstraint] using h
    obtain ⟨a, b, ha, hb, hab, he⟩ := hsegment
    have hx0 : dotProduct (evaluatedRow H r) x = 0 := by
      apply weakSignConstraint_zero_left (s r) (hx.2 r) (hy.2 r) ha hb
      rw [← he] at hz0
      simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using hz0
    cases t r <;> simp [weakSignConstraint, hx0]

theorem weakSignCell_subset_iff_extremePoints {m n : ℕ}
    (H : PayoffMatrix m (n + 1)) (s t : RowLabel m (n + 1) → SignType) :
    weakSignCell H s ⊆ weakSignCell H t ↔
      (weakSignCell H s).extremePoints ℝ ⊆ weakSignCell H t := by
  rw [← (weakSignCell_convexHull_extremePoints H s)]
  rw [(weakSignCell_convex H t).convexHull_subset_iff,
    weakSignCell_convexHull_extremePoints H s]

/-- One neighborhood preserves all inclusions of weak cells. Together with
`weakSignCell_inter_isExtreme`, this proves the common-face incidence claim
at the level of the actual closed sets. -/
theorem all_weak_cell_inclusions_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ s t : RowLabel m (n + 1) → SignType,
        (weakSignCell (perturbTable G e) s ⊆ weakSignCell (perturbTable G e) t ↔
          weakSignCell G s ⊆ weakSignCell G t) := by
  obtain ⟨radius, hr, he⟩ := all_candidate_cell_incidence_radius hG
  refine ⟨radius, hr, ?_⟩
  intro e hed s t
  rw [weakSignCell_subset_iff_extremePoints, weakSignCell_subset_iff_extremePoints]
  constructor
  · intro h q hq
    obtain ⟨B, rfl⟩ := extreme_eq_candidate G s hq
    have hb := (he e hed B s).mpr hq.1
    exact (he e hed B t).mp (h (feasible_candidate_extreme G B e s hb))
  · intro h q hq
    obtain ⟨B, rfl⟩ := extreme_eq_base_candidate G e s hq
    have hb := (he e hed B s).mp hq.1
    have hbext : affineCandidate G B.val 0 ∈ (weakSignCell G s).extremePoints ℝ := by
      simpa only [perturbTable_zero] using feasible_candidate_extreme G B 0 s
        (by simpa only [perturbTable_zero] using hb)
    exact (he e hed B t).mpr (h hbext)

#print axioms weakSignCell_inter_isExtreme
#print axioms all_weak_cell_inclusions_radius

end KM.Geometry
