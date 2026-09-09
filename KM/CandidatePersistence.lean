import KM.GeometryStability

/-! Zero persistence for candidate comparisons, `lem:isotopy` 1243–1245. -/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace KM.Geometry

@[simp] theorem perturbTable_zero {m k : ℕ} (G : PayoffMatrix m k) :
    perturbTable G (0 : Fin m → ℝ) = G := by
  funext a c
  simp [perturbTable]

/-- Replacing the normalization row by `r` makes the matrix singular exactly
when `r` annihilates the normalized kernel of the remaining rows. -/
theorem det_updateRow_zero_iff {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v r : Fin (n + 1) → ℝ) (hA : A.det ≠ 0)
    (hv : A.mulVec v = Pi.single 0 1) :
    (A.updateRow 0 r).det = 0 ↔ dotProduct r v = 0 := by
  have hAi : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hA))
  have hvne : v ≠ 0 := by
    intro h
    have h0 := congrFun hv 0
    simp [h] at h0
  constructor
  · intro hd
    obtain ⟨z, hz, hDz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    let α : ℝ := A.mulVec z 0
    have hAz : A.mulVec z = α • (Pi.single 0 1 : Fin (n + 1) → ℝ) := by
      funext j
      by_cases hj : j = 0
      · simp [hj, α]
      · have hjz := congrFun hDz j
        simpa [Matrix.mulVec, Matrix.updateRow_ne hj, hj] using hjz
    have hzeq : z = α • v := hAi (by rw [Matrix.mulVec_smul, hv]; exact hAz)
    have hα : α ≠ 0 := by
      intro h
      apply hz
      rw [hzeq, h, zero_smul]
    have hrz : dotProduct r z = 0 := by
      have h0 := congrFun hDz 0
      simpa [Matrix.mulVec] using h0
    rw [hzeq, dotProduct_smul, smul_eq_mul] at hrz
    exact (mul_eq_zero.mp hrz).resolve_left hα
  · intro hr
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v, hvne, ?_⟩
    funext j
    by_cases hj : j = 0
    · simpa [hj, Matrix.mulVec] using hr
    · have hjv := congrFun hv j
      simpa [Matrix.mulVec, Matrix.updateRow_ne hj, hj] using hjv

theorem affineCandidate_perturbed_solution {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e : Fin m → ℝ)
    (hdet : (candidateMatrix G B).det ≠ 0) :
    (candidateMatrix (perturbTable G e) B).mulVec (affineCandidate G B e) = Pi.single 0 1 := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [candidateMatrix, Matrix.mulVec, dotProduct] using affineCandidate_sum G B e hdet
  · simpa [candidateMatrix, Matrix.mulVec, dotProduct] using affineCandidate_active G B e hdet i

theorem candidateMatrix_updateRow {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (r : RowLabel m (n + 1)) :
    (fun i j => evaluatedRow G ((Fin.cons r B : Fin (n + 1) → RowLabel m (n + 1)) i) j) =
      (candidateMatrix G B).updateRow 0 (evaluatedRow G r) := by
  funext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · simp
  · simp [candidateMatrix]

/-- All comparisons which vanish at the unperturbed candidate vanish at
every perturbed candidate.  Genericity is the only nonalgebraic premise. -/
theorem candidateEvaluation_zero_persists {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (hdet : (candidateMatrix G B).det ≠ 0)
    (r : RowLabel m (n + 1))
    (hzero : dotProduct (evaluatedRow G r) (affineCandidate G B 0) = 0)
    (e : Fin m → ℝ) :
    dotProduct (evaluatedRow (perturbTable G e) r) (affineCandidate G B e) = 0 := by
  have hsol0 : (candidateMatrix G B).mulVec (affineCandidate G B 0) = Pi.single 0 1 := by
    simpa only [perturbTable_zero] using affineCandidate_perturbed_solution G B 0 hdet
  have hd0 : Matrix.det (fun i j => evaluatedRow G
      ((Fin.cons r B : Fin (n + 1) → RowLabel m (n + 1)) i) j) = 0 := by
    rw [candidateMatrix_updateRow]
    exact (det_updateRow_zero_iff _ _ _ hdet hsol0).mpr hzero
  have hde := rowList_vanishing_persists hG (Fin.cons r B) hd0 (perturbTable G e)
  rw [candidateMatrix_updateRow] at hde
  have hdet' : (candidateMatrix (perturbTable G e) B).det ≠ 0 := by
    rwa [candidateMatrix_det_perturb]
  exact (det_updateRow_zero_iff _ _ _ hdet'
    (affineCandidate_perturbed_solution G B e hdet)).mp hde

abbrev NonsingularCandidate {m n : ℕ} (G : PayoffMatrix m (n + 1)) :=
  {B : Fin n → RowLabel m (n + 1) // (candidateMatrix G B).det ≠ 0}

/-- One radius fixes all row-evaluation signs for every nonsingular candidate
list, including exact zeros.  No feasibility or face assumptions are used. -/
theorem all_candidate_signs_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ B : NonsingularCandidate G, ∀ r : RowLabel m (n + 1),
        SignType.sign (dotProduct (evaluatedRow (perturbTable G e) r)
          (affineCandidate G B.val e)) =
        SignType.sign (dotProduct (evaluatedRow G r) (affineCandidate G B.val 0)) := by
  let f : (NonsingularCandidate G × RowLabel m (n + 1)) → (Fin m → ℝ) → ℝ :=
    fun p e => dotProduct (evaluatedRow (perturbTable G e) p.2) (affineCandidate G p.1.val e)
  have hf : ∀ p, ContinuousAt (f p) 0 := by
    intro p
    exact (row_evaluation_continuous G p.1.val p.2).continuousAt
  have hz : ∀ p, f p 0 = 0 → ∀ e, f p e = 0 := by
    intro p hp e
    apply candidateEvaluation_zero_persists hG p.1.val p.1.property p.2
    simpa only [f, perturbTable_zero] using hp
  obtain ⟨radius, hr, he⟩ := Metric.eventually_nhds_iff.mp
    (finite_signs_eventually_of_zero_persistence f 0 hf hz)
  refine ⟨radius, hr, ?_⟩
  intro e hed B r
  simpa only [f, perturbTable_zero] using he hed (B, r)

/-- All candidate coordinate supports are fixed throughout one neighborhood
of zero.  This is the support assertion of Step 2, derived from genericity. -/
theorem all_candidate_supports_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ B : NonsingularCandidate G, ∀ c : Fin (n + 1),
        affineCandidate G B.val e c = 0 ↔ affineCandidate G B.val 0 c = 0 := by
  obtain ⟨radius, hr, he⟩ := all_candidate_signs_radius hG
  refine ⟨radius, hr, ?_⟩
  intro e hed B c
  have h := he e hed B (Sum.inl c)
  simp [evaluatedRow, dotProduct] at h
  rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]

#print axioms all_candidate_supports_radius

theorem affineCandidate_unique {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e : Fin m → ℝ)
    (hdet : (candidateMatrix G B).det ≠ 0) (v : Fin (n + 1) → ℝ)
    (hsum : ∑ c, v c = 1)
    (hactive : ∀ i, dotProduct (evaluatedRow (perturbTable G e) (B i)) v = 0) :
    v = affineCandidate G B e := by
  have hdet' : (candidateMatrix (perturbTable G e) B).det ≠ 0 := by
    rwa [candidateMatrix_det_perturb]
  have hinj : Function.Injective (candidateMatrix (perturbTable G e) B).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((candidateMatrix (perturbTable G e) B).isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr hdet'))
  apply hinj
  rw [affineCandidate_perturbed_solution G B e hdet]
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [candidateMatrix, Matrix.mulVec, dotProduct] using hsum
  · simpa [candidateMatrix, Matrix.mulVec] using hactive i

theorem candidate_eq_iff_active {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B D : NonsingularCandidate G) (e : Fin m → ℝ) :
    affineCandidate G B.val e = affineCandidate G D.val e ↔
      ∀ i, dotProduct (evaluatedRow (perturbTable G e) (D.val i))
        (affineCandidate G B.val e) = 0 := by
  constructor
  · intro h i
    rw [h]
    exact affineCandidate_active G D.val e D.property i
  · intro h
    exact affineCandidate_unique G D.val e D.property _
      (affineCandidate_sum G B.val e B.property) h

/-- Candidate equality relations are fixed on a common neighborhood, as
claimed at source line 1245. -/
theorem all_candidate_coincidences_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ B D : NonsingularCandidate G,
        (affineCandidate G B.val e = affineCandidate G D.val e ↔
          affineCandidate G B.val 0 = affineCandidate G D.val 0) := by
  obtain ⟨radius, hr, he⟩ := all_candidate_signs_radius hG
  refine ⟨radius, hr, ?_⟩
  intro e hed B D
  rw [candidate_eq_iff_active, candidate_eq_iff_active]
  simp only [perturbTable_zero]
  apply forall_congr'
  intro i
  have h := he e hed B (D.val i)
  rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]

/-- Feasibility in the probability simplex is fixed for every candidate in
one neighborhood.  Both boundary and interior candidates are included. -/
theorem all_candidate_feasibility_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ B : NonsingularCandidate G,
        (IsSimplexPoint (affineCandidate G B.val e) ↔
          IsSimplexPoint (affineCandidate G B.val 0)) := by
  obtain ⟨radius, hr, he⟩ := all_candidate_signs_radius hG
  refine ⟨radius, hr, ?_⟩
  intro e hed B
  simp only [IsSimplexPoint, affineCandidate_sum G B.val e B.property,
    affineCandidate_sum G B.val 0 B.property, and_true]
  apply forall_congr'
  intro c
  have h := he e hed B (Sum.inl c)
  simp [evaluatedRow, dotProduct] at h
  rw [← sign_nonneg_iff, h, sign_nonneg_iff]

#print axioms all_candidate_coincidences_radius
#print axioms all_candidate_feasibility_radius

end KM.Geometry
