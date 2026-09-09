import KM.BeliefCorrection

/-! The fixed-matrix candidate formula in `lem:isotopy`, 1233–1243.
The normalization row is listed first; row-order invariance is proved in
`KM.ExceptionalSet`.  Candidate feasibility and polytopal incidence are not
assumed or asserted here. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

def rowDelta {m k : ℕ} (e : Fin m → ℝ) : RowLabel m k → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl p) => e p.1.1 - e p.1.2
  | Sum.inr (Sum.inr _) => 0

theorem evaluatedRow_perturb {m k : ℕ} (G : PayoffMatrix m k)
    (e : Fin m → ℝ) (r : RowLabel m k) (c : Fin k) :
    evaluatedRow (perturbTable G e) r c = evaluatedRow G r c + rowDelta e r := by
  rcases r with j | (p | u)
  · simp [evaluatedRow, rowDelta]
  · simp only [evaluatedRow, rowDelta, perturbTable]
    ring
  · simp [evaluatedRow, rowDelta]

def candidateMatrix {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Fin.cons (fun _ => 1) (fun i => evaluatedRow G (B i))

/-- Row perturbations parallel to the normalization row do not change the
candidate determinant, including when it is zero. -/
theorem candidateMatrix_det_perturb {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e : Fin m → ℝ) :
    (candidateMatrix (perturbTable G e) B).det = (candidateMatrix G B).det := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const
    (Fin.cons 0 (fun i => rowDelta e (B i))) 0 (by simp)
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [candidateMatrix]
  · simpa [candidateMatrix] using evaluatedRow_perturb G e (B a) j

def affineCandidate {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e : Fin m → ℝ) : Fin (n + 1) → ℝ :=
  Matrix.mulVec (candidateMatrix G B)⁻¹ (Fin.cons 1 (fun i => -rowDelta e (B i)))

theorem affineCandidate_solution {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e : Fin m → ℝ)
    (hdet : (candidateMatrix G B).det ≠ 0) :
    Matrix.mulVec (candidateMatrix G B) (affineCandidate G B e) =
      Fin.cons 1 (fun i => -rowDelta e (B i)) := by
  dsimp [affineCandidate]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

theorem affineCandidate_sum {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e : Fin m → ℝ)
    (hdet : (candidateMatrix G B).det ≠ 0) :
    ∑ c, affineCandidate G B e c = 1 := by
  have h := congrFun (affineCandidate_solution G B e hdet) 0
  simpa [candidateMatrix, Matrix.mulVec, dotProduct] using h

theorem affineCandidate_active {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e : Fin m → ℝ)
    (hdet : (candidateMatrix G B).det ≠ 0) (i : Fin n) :
    ∑ c, evaluatedRow (perturbTable G e) (B i) c * affineCandidate G B e c = 0 := by
  have h := congrFun (affineCandidate_solution G B e hdet) i.succ
  have hs := affineCandidate_sum G B e hdet
  simp only [candidateMatrix, Matrix.mulVec, Fin.cons_succ, dotProduct] at h
  simp_rw [evaluatedRow_perturb, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hs, mul_one, h]
  ring

theorem rowDelta_continuous {m k : ℕ} (r : RowLabel m k) :
    Continuous (fun e : Fin m → ℝ => rowDelta e r) := by
  rcases r with j | (p | u)
  · exact continuous_const
  · exact (continuous_apply _).sub (continuous_apply _)
  · exact continuous_const

/-- Only the right-hand side changes with the perturbation; no inverse of a
moving singular matrix is used. -/
theorem affineCandidate_continuous {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) : Continuous (affineCandidate G B) := by
  apply Continuous.matrix_mulVec continuous_const
  apply Continuous.finCons continuous_const
  exact continuous_pi fun i => (rowDelta_continuous (B i)).neg

end KM.Geometry
