import KM.ChainIndependence

/-! Actual inverse-matrix barycentric coordinates for full face chains,
including joint continuity in the point and perturbation. The claim that the
chain regions cover the whole simplex is proved in `KM.FaceChainCoverage`
using all chains of length at most the number of coordinates. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

def chainMatrix {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType) (e : Fin m → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun c i => cellBarycenter G (s i) e c

def chainCoordinates {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType)
    (p : (Fin (n + 1) → ℝ) × (Fin m → ℝ)) : Fin (n + 1) → ℝ :=
  (chainMatrix G s p.2)⁻¹.mulVec p.1

theorem chainMatrix_continuous {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType) : Continuous (chainMatrix G s) := by
  apply continuous_pi
  intro c
  apply continuous_pi
  intro i
  exact (continuous_apply c).comp (cellBarycenter_continuous G (s i))

theorem chainCoordinates_reconstruct {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType)
    (p : (Fin (n + 1) → ℝ) × (Fin m → ℝ))
    (hdet : (chainMatrix G s p.2).det ≠ 0) :
    (chainMatrix G s p.2).mulVec (chainCoordinates G s p) = p.1 := by
  simp only [chainCoordinates, Matrix.mulVec_mulVec]
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

theorem chainCoordinates_sum {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType)
    (hn : ∀ i, (weakSignCell G (s i)).Nonempty)
    (p : (Fin (n + 1) → ℝ) × (Fin m → ℝ)) (hp : ∑ c, p.1 c = 1)
    (hdet : (chainMatrix G s p.2).det ≠ 0) :
    ∑ i, chainCoordinates G s p i = 1 := by
  have h := congrArg (fun q : Fin (n + 1) → ℝ => ∑ c, q c)
    (chainCoordinates_reconstruct G s p hdet)
  simp only [Matrix.mulVec, dotProduct, chainMatrix] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.sum_mul, cellBarycenter_sum G _ (hn _) p.2, one_mul] at h
  exact h.trans hp

/-- This is joint continuity, with both arguments varying. Invertibility is
an explicit algebraic condition here and is supplied for all generic chains
by `all_chainCoordinates_continuous_radius` below. -/
theorem chainCoordinates_continuousAt {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType)
    (p : (Fin (n + 1) → ℝ) × (Fin m → ℝ))
    (hdet : (chainMatrix G s p.2).det ≠ 0) : ContinuousAt (chainCoordinates G s) p := by
  have hA : ContinuousAt (fun p : (Fin (n + 1) → ℝ) × (Fin m → ℝ) => chainMatrix G s p.2) p :=
    ((chainMatrix_continuous G s).comp continuous_snd).continuousAt
  have hinv : ContinuousAt (fun p : (Fin (n + 1) → ℝ) × (Fin m → ℝ) => (chainMatrix G s p.2)⁻¹) p :=
    (continuousAt_matrix_inv _ (by simpa only [Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ hdet))).comp hA
  have hm : Continuous (fun x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × (Fin (n + 1) → ℝ) =>
      x.1.mulVec x.2) := continuous_fst.matrix_mulVec continuous_snd
  exact hm.continuousAt.comp (hinv.prodMk continuous_fst.continuousAt)

theorem all_chainCoordinates_continuous_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ s : Fin (n + 1) → RowLabel m (n + 1) → SignType,
        (∀ i, (strictSignCell G (s i)).Nonempty) →
        (∀ i j, i < j → weakSignCell G (s i) ⊂ weakSignCell G (s j)) →
        ∀ p : (Fin (n + 1) → ℝ) × (Fin m → ℝ), dist p.2 0 < radius →
          (chainMatrix G s p.2).det ≠ 0 ∧ ContinuousAt (chainCoordinates G s) p := by
  obtain ⟨radius, hr, he⟩ := all_barycentric_chains_independent_radius hG
  refine ⟨radius, hr, ?_⟩
  intro s hn hc p hp
  have hli : LinearIndependent ℝ (chainMatrix G s p.2).col := he p.2 hp (n + 1) s hn hc
  have hunit := Matrix.linearIndependent_cols_iff_isUnit.mp hli
  have hdet := isUnit_iff_ne_zero.mp ((chainMatrix G s p.2).isUnit_iff_isUnit_det.mp hunit)
  exact ⟨hdet, chainCoordinates_continuousAt G s p hdet⟩

#print axioms all_chainCoordinates_continuous_radius

/-- Each full-chain coordinate region is closed in the common parameter
domain. The finiteness/coverage/pasting of these regions is not assumed here. -/
theorem all_chain_coordinate_regions_closed {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ s : Fin (n + 1) → RowLabel m (n + 1) → SignType,
        (∀ i, (strictSignCell G (s i)).Nonempty) →
        (∀ i j, i < j → weakSignCell G (s i) ⊂ weakSignCell G (s j)) →
        IsClosed {p : {p : (Fin (n + 1) → ℝ) × (Fin m → ℝ) // dist p.2 0 < radius} |
          ∀ i, 0 ≤ chainCoordinates G s p.val i} := by
  obtain ⟨radius, hr, he⟩ := all_chainCoordinates_continuous_radius hG
  refine ⟨radius, hr, ?_⟩
  intro s hn hc
  have hcont : Continuous (fun p : {p : (Fin (n + 1) → ℝ) × (Fin m → ℝ) // dist p.2 0 < radius} =>
      chainCoordinates G s p.val) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact ((he s hn hc p.val p.property).2).comp continuous_subtype_val.continuousAt
  have heq : {p : {p : (Fin (n + 1) → ℝ) × (Fin m → ℝ) // dist p.2 0 < radius} |
      ∀ i, 0 ≤ chainCoordinates G s p.val i} =
      ⋂ i, {p | 0 ≤ chainCoordinates G s p.val i} := by ext p; simp
  rw [heq]
  exact isClosed_iInter (fun i => isClosed_le continuous_const ((continuous_apply i).comp hcont))

#print axioms all_chain_coordinate_regions_closed

end KM.Geometry
