import KM.FinitePasting

/-! The finite family of actual chains and their concrete Gram-coordinate
formulas, used to assemble the global correction. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace KM.Geometry

abbrev FiniteChain {m n : ℕ} (G : PayoffMatrix m (n + 1)) :=
  {c : Σ l : Fin (n + 2), Fin l.val → RowLabel m (n + 1) → SignType //
    (∀ i, (strictSignCell G (c.2 i)).Nonempty) ∧
    (∀ i j, i < j → weakSignCell G (c.2 i) ⊂ weakSignCell G (c.2 j))}

def finiteChainMatrix {m n : ℕ} (G : PayoffMatrix m (n + 1)) (c : FiniteChain G)
    (e : Fin m → ℝ) : Matrix (Fin (n + 1)) (Fin c.val.1.val) ℝ :=
  fun a i => cellBarycenter G (c.val.2 i) e a

def finiteChainWeights {m n : ℕ} (G : PayoffMatrix m (n + 1)) (c : FiniteChain G)
    (q : Fin (n + 1) → ℝ) (e : Fin m → ℝ) : Fin c.val.1.val → ℝ :=
  gramCoordinates (finiteChainMatrix G c e) q

def finiteChainFormula {m n : ℕ} (G : PayoffMatrix m (n + 1)) (c : FiniteChain G)
    (lam : ℝ) (q : Fin (n + 1) → ℝ) (e : Fin m → ℝ) : Fin (n + 1) → ℝ :=
  weightedBelief (finiteChainWeights G c q e)
    (fun i => correctionAtVertex (cellBarycenter G (c.val.2 i) 0) (cellBarycenter G (c.val.2 i) e) lam)

theorem generic_geometry_neighborhood {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      (∀ c : FiniteChain G, ∀ i, cellBarycenter G (c.val.2 i) e ∈
        strictSignCell (perturbTable G e) (c.val.2 i)) ∧
      (∀ c : FiniteChain G, ∀ i j, i < j → weakSignCell (perturbTable G e) (c.val.2 i) ⊂
        weakSignCell (perturbTable G e) (c.val.2 j)) ∧
      (∀ q : Fin (n + 1) → ℝ, IsSimplexPoint q → ∃ c : FiniteChain G,
        ∃ w : Fin c.val.1.val → ℝ, IsSimplexPoint w ∧
          q = weightedBelief w (fun i => cellBarycenter G (c.val.2 i) e)) := by
  obtain ⟨rb, hrb, hb⟩ := all_cell_barycenters_strict_radius hG
  obtain ⟨ri, hri, hi⟩ := all_weak_cell_inclusions_radius hG
  obtain ⟨rc, hrc, hc⟩ := all_face_chains_cover_simplex_radius hG
  refine ⟨min rb (min ri rc), lt_min hrb (lt_min hri hrc), ?_⟩
  intro e hed
  have heb : dist e 0 < rb := lt_of_lt_of_le hed (min_le_left _ _)
  have hei : dist e 0 < ri := lt_of_lt_of_le hed ((min_le_right _ _).trans (min_le_left _ _))
  have hec : dist e 0 < rc := lt_of_lt_of_le hed ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun c i => hb e heb (c.val.2 i) (c.property.1 i), ?_, ?_⟩
  · intro c i j hij
    have hbase := c.property.2 i j hij
    rw [Set.ssubset_def] at hbase ⊢
    exact ⟨(hi e hei _ _).mpr hbase.1, fun hrev => hbase.2 ((hi e hei _ _).mp hrev)⟩
  · intro q hq
    obtain ⟨l, hl, t, w, htn, htc, hw, hqrep⟩ := hc e hec q hq
    exact ⟨⟨⟨⟨l, by omega⟩, t⟩, htn, htc⟩, w, hw, hqrep⟩

theorem finiteChainMatrix_continuous {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (c : FiniteChain G) : Continuous (finiteChainMatrix G c) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro i
  exact (continuous_apply a).comp (cellBarycenter_continuous G (c.val.2 i))

theorem finiteChainMatrix_mulVec {m n : ℕ} (G : PayoffMatrix m (n + 1)) (c : FiniteChain G)
    (e : Fin m → ℝ) (w : Fin c.val.1.val → ℝ) :
    (finiteChainMatrix G c e).mulVec w = weightedBelief w (fun i => cellBarycenter G (c.val.2 i) e) := by
  funext a
  simp only [finiteChainMatrix, Matrix.mulVec, dotProduct, weightedBelief]
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

theorem finiteChainWeights_represent {m n : ℕ} (G : PayoffMatrix m (n + 1)) (c : FiniteChain G)
    (e : Fin m → ℝ) (w : Fin c.val.1.val → ℝ)
    (hli : LinearIndependent ℝ (finiteChainMatrix G c e).col) :
    finiteChainWeights G c (weightedBelief w (fun i => cellBarycenter G (c.val.2 i) e)) e = w := by
  rw [← finiteChainMatrix_mulVec]
  exact gramCoordinates_mulVec _ hli w

theorem finiteChainWeights_sum {m n : ℕ} (G : PayoffMatrix m (n + 1)) (c : FiniteChain G)
    (q : Fin (n + 1) → ℝ) (e : Fin m → ℝ) (hq : ∑ a, q a = 1)
    (hrec : (finiteChainMatrix G c e).mulVec (finiteChainWeights G c q e) = q) :
    ∑ i, finiteChainWeights G c q e i = 1 := by
  have h := congrArg (fun v : Fin (n + 1) → ℝ => ∑ a, v a) hrec
  simp only [finiteChainMatrix, Matrix.mulVec, dotProduct] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.sum_mul, cellBarycenter_sum G _
    ((c.property.1 _).mono (strictSignCell_subset_weak G _)) e, one_mul] at h
  exact h.trans hq

theorem errorBall_dist_le {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (e : errorBall m κ) : dist e.val 0 ≤ κ := by
  rw [dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hκ).mpr (fun a => by simpa only [Real.norm_eq_abs] using e.property a)

#print axioms generic_geometry_neighborhood

end KM.Geometry
