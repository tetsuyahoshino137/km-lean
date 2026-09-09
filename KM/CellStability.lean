import KM.CellVertices

/-! Cell-vertex incidences under the payoff perturbation, `lem:isotopy` 1251–1253. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

theorem affineCandidate_rebase {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e : Fin m → ℝ)
    (hdet : (candidateMatrix G B).det ≠ 0) :
    affineCandidate (perturbTable G e) B 0 = affineCandidate G B e := by
  have hdet' : (candidateMatrix (perturbTable G e) B).det ≠ 0 := by
    rwa [candidateMatrix_det_perturb]
  apply affineCandidate_unique G B e hdet
  · exact affineCandidate_sum (perturbTable G e) B 0 hdet'
  · intro i
    simpa only [perturbTable_zero] using affineCandidate_active (perturbTable G e) B 0 hdet' i

theorem extreme_eq_base_candidate {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (e : Fin m → ℝ) (s : RowLabel m (n + 1) → SignType) {q : Fin (n + 1) → ℝ}
    (hq : q ∈ (weakSignCell (perturbTable G e) s).extremePoints ℝ) :
    ∃ B : NonsingularCandidate G, q = affineCandidate G B.val e := by
  obtain ⟨B, hB⟩ := extreme_eq_candidate (perturbTable G e) s hq
  have hdet : (candidateMatrix G B.val).det ≠ 0 := by
    have h := B.property
    rwa [candidateMatrix_det_perturb] at h
  refine ⟨⟨B.val, hdet⟩, ?_⟩
  rw [hB, affineCandidate_rebase G B.val e hdet]

/-- One radius preserves the incidence of every candidate with every weak
sign cell, simultaneously for all sign patterns. -/
theorem all_candidate_cell_incidence_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ B : NonsingularCandidate G, ∀ s : RowLabel m (n + 1) → SignType,
        (affineCandidate G B.val e ∈ weakSignCell (perturbTable G e) s ↔
          affineCandidate G B.val 0 ∈ weakSignCell G s) := by
  obtain ⟨radius, hr, he⟩ := all_candidate_signs_radius hG
  refine ⟨radius, hr, ?_⟩
  intro e hed B s
  apply and_congr
  · simp only [IsSimplexPoint, affineCandidate_sum G B.val e B.property,
      affineCandidate_sum G B.val 0 B.property, and_true]
    apply forall_congr'
    intro c
    have hc := he e hed B (Sum.inl c)
    simp [evaluatedRow, dotProduct] at hc
    rw [← sign_nonneg_iff, hc, sign_nonneg_iff]
  · apply forall_congr'
    intro r
    exact weakSignConstraint_iff_of_sign_eq (s r) (he e hed B r)

/-- The complete vertex sets throughout the neighborhood are obtained from
the same baseline feasible candidate lists.  Repetitions are permitted in the
indexing and do not change the sets of actual vertices. -/
theorem all_cell_vertex_sets_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ s : RowLabel m (n + 1) → SignType,
        (weakSignCell (perturbTable G e) s).extremePoints ℝ =
          {q | ∃ B : NonsingularCandidate G,
            affineCandidate G B.val 0 ∈ weakSignCell G s ∧ q = affineCandidate G B.val e} := by
  obtain ⟨radius, hr, he⟩ := all_candidate_cell_incidence_radius hG
  refine ⟨radius, hr, ?_⟩
  intro e hed s
  ext q
  constructor
  · intro hq
    obtain ⟨B, hB⟩ := extreme_eq_base_candidate G e s hq
    refine ⟨B, ?_, hB⟩
    exact (he e hed B s).mp (hB ▸ hq.1)
  · rintro ⟨B, hB, rfl⟩
    exact feasible_candidate_extreme G B e s ((he e hed B s).mpr hB)

theorem all_weak_cell_nonemptiness_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ s : RowLabel m (n + 1) → SignType,
        ((weakSignCell (perturbTable G e) s).Nonempty ↔ (weakSignCell G s).Nonempty) := by
  obtain ⟨radius, hr, he⟩ := all_candidate_cell_incidence_radius hG
  refine ⟨radius, hr, ?_⟩
  intro e hed s
  constructor
  · intro hn
    obtain ⟨q, hq⟩ := (weakSignCell_compact (perturbTable G e) s).extremePoints_nonempty hn
    obtain ⟨B, hB⟩ := extreme_eq_base_candidate G e s hq
    exact ⟨affineCandidate G B.val 0, (he e hed B s).mp (hB ▸ hq.1)⟩
  · intro hn
    obtain ⟨q, hq⟩ := (weakSignCell_compact G s).extremePoints_nonempty hn
    obtain ⟨B, hB⟩ := extreme_eq_candidate G s hq
    exact ⟨affineCandidate G B.val e, (he e hed B s).mpr (hB ▸ hq.1)⟩

#print axioms all_cell_vertex_sets_radius
#print axioms all_weak_cell_nonemptiness_radius

end KM.Geometry
