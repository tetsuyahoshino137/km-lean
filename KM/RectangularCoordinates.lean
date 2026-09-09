import KM.FaceChainCoverage

/-! Gram-inverse coordinates for every independent finite chain, including
short chains. This avoids assuming extension to a maximal full-dimensional
chain in the continuity argument. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

theorem gram_det_nonzero {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (hli : LinearIndependent ℝ A.col) : (A.transpose * A).det ≠ 0 := by
  intro hzero
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  have hdot : dotProduct (A.mulVec v) (A.mulVec v) = 0 := by
    have h := congrArg (dotProduct v) hAv
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at h
    simpa only [Matrix.vecMul_transpose, dotProduct_zero] using h
  have hAvzero : A.mulVec v = 0 := dotProduct_self_eq_zero.mp hdot
  have hinj := Matrix.mulVec_injective_iff.mpr hli
  exact hv (hinj (by simpa using hAvzero))

def gramCoordinates {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ) (q : Fin k → ℝ) : Fin l → ℝ :=
  (A.transpose * A)⁻¹.mulVec (A.transpose.mulVec q)

theorem gramCoordinates_mulVec {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (hli : LinearIndependent ℝ A.col) (w : Fin l → ℝ) : gramCoordinates A (A.mulVec w) = w := by
  simp only [gramCoordinates, Matrix.mulVec_mulVec]
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gram_det_nonzero A hli)), Matrix.one_mulVec]

theorem gramCoordinates_continuousAt {E : Type*} [TopologicalSpace E] {k l : ℕ}
    (A : E → Matrix (Fin k) (Fin l) ℝ) (q : E → Fin k → ℝ) (p : E)
    (hA : ContinuousAt A p) (hq : ContinuousAt q p) (hli : LinearIndependent ℝ (A p).col) :
    ContinuousAt (fun e => gramCoordinates (A e) (q e)) p := by
  have htr : Continuous (fun M : Matrix (Fin k) (Fin l) ℝ => M.transpose) :=
    continuous_id.matrix_transpose
  have hmul : Continuous (fun M : Matrix (Fin k) (Fin l) ℝ => M.transpose * M) :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  have hg := hmul.continuousAt.comp hA
  have hinv : ContinuousAt (fun e => ((A e).transpose * A e)⁻¹) p :=
    (continuousAt_matrix_inv _ (by simpa only [Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ (gram_det_nonzero (A p) hli)))).comp hg
  have hmv₁ : Continuous (fun z : Matrix (Fin l) (Fin k) ℝ × (Fin k → ℝ) => z.1.mulVec z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hrhs := hmv₁.continuousAt.comp ((htr.continuousAt.comp hA).prodMk hq)
  have hmv₂ : Continuous (fun z : Matrix (Fin l) (Fin l) ℝ × (Fin l → ℝ) => z.1.mulVec z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact hmv₂.continuousAt.comp (hinv.prodMk hrhs)

def shortChainMatrix {m k l : ℕ} (G : PayoffMatrix m k)
    (s : Fin l → RowLabel m k → SignType) (center : (RowLabel m k → SignType) → Fin k → ℝ) :
    Matrix (Fin k) (Fin l) ℝ := fun c i => center (s i) c

theorem shortChainMatrix_mulVec {m k l : ℕ} (G : PayoffMatrix m k)
    (s : Fin l → RowLabel m k → SignType) (center : (RowLabel m k → SignType) → Fin k → ℝ)
    (w : Fin l → ℝ) : (shortChainMatrix G s center).mulVec w = weightedBelief w (fun i => center (s i)) := by
  funext c
  simp only [shortChainMatrix, Matrix.mulVec, weightedBelief, dotProduct]
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

#print axioms gram_det_nonzero
#print axioms gramCoordinates_continuousAt

end KM.Geometry
