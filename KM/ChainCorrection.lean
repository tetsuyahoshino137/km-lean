import KM.WeightedSigns

/-! The actual continuous correction formula on one full face-chain region.
This file does not select a chain globally or assume a triangulation theorem. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

def chainCorrection {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType) (lam : ℝ)
    (p : (Fin (n + 1) → ℝ) × (Fin m → ℝ)) : Fin (n + 1) → ℝ :=
  weightedBelief (chainCoordinates G s p)
    (fun i => correctionAtVertex (cellBarycenter G (s i) 0) (cellBarycenter G (s i) p.2) lam)

theorem chainCoordinates_weighted_reconstruct {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType)
    (p : (Fin (n + 1) → ℝ) × (Fin m → ℝ))
    (hdet : (chainMatrix G s p.2).det ≠ 0) :
    weightedBelief (chainCoordinates G s p) (fun i => cellBarycenter G (s i) p.2) = p.1 := by
  have hw : weightedBelief (chainCoordinates G s p) (fun i => cellBarycenter G (s i) p.2) =
      (chainMatrix G s p.2).mulVec (chainCoordinates G s p) := by
    funext c
    simp only [weightedBelief, chainMatrix, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  exact hw.trans (chainCoordinates_reconstruct G s p hdet)

theorem chainCorrection_continuousAt {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType) (lam : ℝ)
    (p : (Fin (n + 1) → ℝ) × (Fin m → ℝ))
    (hdet : (chainMatrix G s p.2).det ≠ 0) : ContinuousAt (chainCorrection G s lam) p := by
  have ht := chainCoordinates_continuousAt G s p hdet
  apply continuousAt_pi.mpr
  intro c
  simp only [chainCorrection, weightedBelief, ContinuousAt]
  apply tendsto_finset_sum
  intro i hi
  apply ((continuous_apply i).continuousAt.comp ht).mul
  have hcorr : Continuous (fun e : Fin m → ℝ =>
      correctionAtVertex (cellBarycenter G (s i) 0) (cellBarycenter G (s i) e) lam c) := by
    exact (continuous_const.sub ((continuous_apply c).comp (cellBarycenter_continuous G (s i)))).div_const lam
  exact (hcorr.comp continuous_snd).continuousAt

theorem chainCorrection_simplex {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType)
    (hn : ∀ i, (weakSignCell G (s i)).Nonempty)
    (p : (Fin (n + 1) → ℝ) × (Fin m → ℝ)) (hp : ∑ c, p.1 c = 1)
    (hdet : (chainMatrix G s p.2).det ≠ 0)
    (ht : ∀ i, 0 ≤ chainCoordinates G s p i) {κ lam : ℝ}
    (hκ : 0 ≤ κ) (he : ∀ a, |p.2 a| ≤ κ) (hlam : 0 < lam)
    (hmass : commonRelativeSlope G * κ ≤ lam) : IsSimplexPoint (chainCorrection G s lam p) := by
  exact weightedBelief_simplex _ _ ⟨ht, chainCoordinates_sum G s hn p hp hdet⟩
    (fun i => cellBarycenter_correction_simplex hG (s i) (hn i) p.2 hκ he hlam hmass)

theorem chainCorrection_mixback {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType)
    (p : (Fin (n + 1) → ℝ) × (Fin m → ℝ))
    (hdet : (chainMatrix G s p.2).det ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    mixture p.1 (chainCorrection G s lam p) lam =
      weightedBelief (chainCoordinates G s p) (fun i => cellBarycenter G (s i) 0) := by
  have h := mixture_weighted_correction (chainCoordinates G s p)
    (fun i => cellBarycenter G (s i) 0) (fun i => cellBarycenter G (s i) p.2) hlam
  rw [chainCoordinates_weighted_reconstruct G s p hdet] at h
  exact h

theorem chainCorrection_zero {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : Fin (n + 1) → RowLabel m (n + 1) → SignType) (q : Fin (n + 1) → ℝ)
    (hdet : (chainMatrix G s 0).det ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    chainCorrection G s lam (q, 0) = q := by
  simp only [chainCorrection, correctionAtVertex_zero _ hlam]
  exact chainCoordinates_weighted_reconstruct G s (q, 0) hdet

theorem maximizers_eq_of_row_signs {m k : ℕ} (G H : PayoffMatrix m k)
    (q v : Fin k → ℝ)
    (hs : ∀ r : RowLabel m k, SignType.sign (dotProduct (evaluatedRow G r) q) =
      SignType.sign (dotProduct (evaluatedRow H r) v)) :
    maximizers (interimPayoff G q) = maximizers (interimPayoff H v) := by
  apply maximizers_eq_of_comparisons
  intro a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h := hs (Sum.inr (Sum.inl ⟨(a, b), hab⟩))
    simp only [evaluatedRow, dotProduct, sub_mul, Finset.sum_sub_distrib] at h
    change 0 ≤ (∑ c, G a c * q c) - (∑ c, G b c * q c) ↔
      0 ≤ (∑ c, H a c * v c) - (∑ c, H b c * v c)
    rw [← sign_nonneg_iff, h, sign_nonneg_iff]
  · simp
  · have h := hs (Sum.inr (Sum.inl ⟨(b, a), hba⟩))
    simp only [evaluatedRow, dotProduct, sub_mul, Finset.sum_sub_distrib] at h
    have hz : (∑ c, G b c * q c) - (∑ c, G a c * q c) ≤ 0 ↔
        (∑ c, H b c * v c) - (∑ c, H a c * v c) ≤ 0 := by
      rw [← sign_nonpos_iff, h, sign_nonpos_iff]
    simpa only [interimPayoff, sub_nonpos, sub_nonneg] using hz

/-- Within every actual full-chain region, the concrete correction preserves
the entire best-response set and every zero coordinate. Genericity supplies
all geometric sign premises used by this theorem. Global coverage and overlap
agreement of the different regions are still required to obtain one global R. -/
theorem all_chain_corrections_sign_support_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ s : Fin (n + 1) → RowLabel m (n + 1) → SignType,
        (∀ i, (strictSignCell G (s i)).Nonempty) →
        (∀ i j, i < j → weakSignCell G (s i) ⊂ weakSignCell G (s j)) →
        ∀ p : (Fin (n + 1) → ℝ) × (Fin m → ℝ), dist p.2 0 < radius →
          IsSimplexPoint p.1 → (∀ i, 0 ≤ chainCoordinates G s p i) →
          ∀ lam : ℝ, 0 < lam →
          maximizers (interimPayoff G (mixture p.1 (chainCorrection G s lam p) lam)) =
            maximizers (fun a => interimPayoff G p.1 a + p.2 a) ∧
          (∀ c, p.1 c = 0 → chainCorrection G s lam p c = 0) := by
  obtain ⟨rc, hrc, hcoord⟩ := all_chainCoordinates_continuous_radius hG
  obtain ⟨rb, hrb, hb⟩ := all_cell_barycenters_strict_radius hG
  obtain ⟨ri, hri, hi⟩ := all_weak_cell_inclusions_radius hG
  refine ⟨min rc (min rb ri), lt_min hrc (lt_min hrb hri), ?_⟩
  intro s hn hc p hed hp ht lam hlam
  have hec : dist p.2 0 < rc := lt_of_lt_of_le hed (min_le_left _ _)
  have heb : dist p.2 0 < rb := lt_of_lt_of_le hed
    ((min_le_right _ _).trans (min_le_left _ _))
  have hei : dist p.2 0 < ri := lt_of_lt_of_le hed
    ((min_le_right _ _).trans (min_le_right _ _))
  have hdet := (hcoord s hn hc p hec).1
  have hbase : ∀ i, cellBarycenter G (s i) 0 ∈ strictSignCell G (s i) := by
    intro i
    simpa only [perturbTable_zero] using hb 0 (by simpa using hrb) (s i) (hn i)
  have hmoved : ∀ i, cellBarycenter G (s i) p.2 ∈ strictSignCell (perturbTable G p.2) (s i) :=
    fun i => hb p.2 heb (s i) (hn i)
  have hsub : ∀ i, weakSignCell G (s i) ⊆ weakSignCell G (s (Fin.last n)) := by
    intro i
    by_cases hil : i = Fin.last n
    · subst i
      exact Set.Subset.rfl
    · exact (hc i (Fin.last n) (lt_of_le_of_ne (Fin.le_last i) hil)).subset
  have hbase_top : ∀ i, cellBarycenter G (s i) 0 ∈ weakSignCell G (s (Fin.last n)) :=
    fun i => hsub i (strictSignCell_subset_weak G (s i) (hbase i))
  have hmoved_top : ∀ i, cellBarycenter G (s i) p.2 ∈
      weakSignCell (perturbTable G p.2) (s (Fin.last n)) := by
    intro i
    exact ((hi p.2 hei (s i) (s (Fin.last n))).mpr (hsub i))
      (strictSignCell_subset_weak (perturbTable G p.2) (s i) (hmoved i))
  have hsigns : ∀ i r, SignType.sign (dotProduct (evaluatedRow G r) (cellBarycenter G (s i) 0)) =
      SignType.sign (dotProduct (evaluatedRow (perturbTable G p.2) r) (cellBarycenter G (s i) p.2)) :=
    fun i r => ((hbase i).2 r).trans ((hmoved i).2 r).symm
  constructor
  · have hrow : ∀ r : RowLabel m (n + 1),
        SignType.sign (dotProduct (evaluatedRow G r) (mixture p.1 (chainCorrection G s lam p) lam)) =
          SignType.sign (dotProduct (evaluatedRow (perturbTable G p.2) r) p.1) := by
      intro r
      have h := weightedBelief_row_sign_eq G (perturbTable G p.2) (s (Fin.last n))
        (chainCoordinates G s p) (fun i => cellBarycenter G (s i) 0)
        (fun i => cellBarycenter G (s i) p.2) ht hbase_top hmoved_top hsigns r
      rw [chainCoordinates_weighted_reconstruct G s p hdet] at h
      rwa [chainCorrection_mixback G s p hdet hlam]
    have h := maximizers_eq_of_row_signs G (perturbTable G p.2)
      (mixture p.1 (chainCorrection G s lam p) lam) p.1 hrow
    have hpay : interimPayoff (perturbTable G p.2) p.1 =
        (fun a => interimPayoff G p.1 a + p.2 a) :=
      funext (interimPayoff_perturb G p.1 hp p.2)
    rwa [hpay] at h
  · intro c hpc
    have hsupp : ∀ i c, cellBarycenter G (s i) p.2 c = 0 → cellBarycenter G (s i) 0 c = 0 := by
      intro i c hzero
      have h := hsigns i (Sum.inl c)
      simpa [evaluatedRow, dotProduct, hzero] using h
    have hq : weightedBelief (chainCoordinates G s p) (fun i => cellBarycenter G (s i) p.2) c = 0 := by
      rw [chainCoordinates_weighted_reconstruct G s p hdet]
      exact hpc
    exact weighted_correction_support (chainCoordinates G s p)
      (fun i => cellBarycenter G (s i) 0) (fun i => cellBarycenter G (s i) p.2)
      ht (fun i c => (hmoved i).1.1 c) hsupp lam c hq

#print axioms chainCorrection_continuousAt
#print axioms chainCorrection_simplex
#print axioms maximizers_eq_of_row_signs
#print axioms all_chain_corrections_sign_support_radius

end KM.Geometry
