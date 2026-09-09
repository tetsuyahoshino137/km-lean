import KM.BoundaryFaces

/-! Coverage by finite chains of faces, using induction on the actual finite
vertex count. The centers are required explicitly to belong to their strict
cells; the constructed barycenters satisfy that condition in the generic
neighborhood. No coverage axiom or complex interface is used. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

def HasFaceChainRepresentation {m k : ℕ} (H : PayoffMatrix m k)
    (center : (RowLabel m k → SignType) → Fin k → ℝ)
    (s : RowLabel m k → SignType) (q : Fin k → ℝ) : Prop :=
  ∃ l : ℕ, ∃ t : Fin l → RowLabel m k → SignType, ∃ w : Fin l → ℝ,
    (∀ i, (strictSignCell H (t i)).Nonempty) ∧
    (∀ i j, i < j → weakSignCell H (t i) ⊂ weakSignCell H (t j)) ∧
    (∀ i, weakSignCell H (t i) ⊆ weakSignCell H s) ∧
    IsSimplexPoint w ∧ q = weightedBelief w (fun i => center (t i))

theorem weak_cell_covered_by_face_chains {m n : ℕ} (H : PayoffMatrix m (n + 1))
    (center : (RowLabel m (n + 1) → SignType) → Fin (n + 1) → ℝ)
    (hcenter : ∀ s, (strictSignCell H s).Nonempty → center s ∈ strictSignCell H s)
    (s : RowLabel m (n + 1) → SignType) (hn : (strictSignCell H s).Nonempty)
    (q : Fin (n + 1) → ℝ) (hq : q ∈ weakSignCell H s) :
    HasFaceChainRepresentation H center s q := by
  have haux : ∀ N : ℕ, ∀ s : RowLabel m (n + 1) → SignType,
      ((weakSignCell H s).extremePoints ℝ).ncard = N →
      (strictSignCell H s).Nonempty → ∀ q ∈ weakSignCell H s,
        HasFaceChainRepresentation H center s q := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro s hcount hn q hq
      by_cases heq : q = center s
      · refine ⟨1, (fun _ => s), (fun _ => 1), (fun _ => hn), ?_,
          (fun _ => Set.Subset.rfl), ?_, ?_⟩
        · intro i j hij
          have hi : i = 0 := Fin.eq_zero i
          have hj : j = 0 := Fin.eq_zero j
          subst i
          subst j
          exact (lt_irrefl _ hij).elim
        · exact ⟨fun _ => zero_le_one, by simp⟩
        · rw [heq]
          funext c
          simp [weightedBelief]
      · obtain ⟨y, hy, hynot, a, ha, ha1, hqdecomp⟩ :=
          weak_cell_ray_boundary H s (hcenter s hn) hq heq
        let u := pointSignPattern H y
        have hu : y ∈ strictSignCell H u := simplex_mem_strictSignCell H y hy.1
        have hup : weakSignCell H u ⊂ weakSignCell H s :=
          boundary_point_proper_face H s hn hy hynot
        have hless : ((weakSignCell H u).extremePoints ℝ).ncard < N := by
          rw [← hcount]
          exact proper_weak_cell_fewer_vertices H u s hup
        obtain ⟨l, t, w, htn, htchain, htsub, hw, hyrep⟩ :=
          ih _ hless u rfl ⟨y, hu⟩ y (strictSignCell_subset_weak H u hu)
        let t' : Fin (l + 1) → RowLabel m (n + 1) → SignType := Fin.snoc t s
        let w' : Fin (l + 1) → ℝ := Fin.snoc (fun i => a * w i) (1 - a)
        refine ⟨l + 1, t', w', ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          cases i using Fin.lastCases with
          | last => simpa [t'] using hn
          | cast i => simpa [t'] using htn i
        · intro i j hij
          cases i using Fin.lastCases with
          | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
          | cast i =>
            cases j using Fin.lastCases with
            | last =>
              simpa [t'] using Set.ssubset_of_subset_of_ssubset (htsub i) hup
            | cast j =>
              simpa [t'] using htchain i j hij
        · intro i
          cases i using Fin.lastCases with
          | last => simp [t']
          | cast i => simpa [t'] using (htsub i).trans hup.subset
        · constructor
          · intro i
            cases i using Fin.lastCases with
            | last => simpa [w'] using sub_nonneg.mpr ha1
            | cast i => simpa [w'] using mul_nonneg ha.le (hw.1 i)
          · simp only [w', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
              ← Finset.mul_sum, hw.2]
            ring
        · rw [hqdecomp, hyrep]
          funext c
          simp only [weightedBelief, w', t', Fin.sum_univ_castSucc, Fin.snoc_castSucc,
            Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          have hsum : (∑ i, a * (w i * center (t i) c)) =
              ∑ i, a * w i * center (t i) c := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          rw [hsum]
          ring
  exact haux _ s rfl hn q hq

/-- Every simplex point is a convex combination along one of the same
baseline face chains, of length at most the number of coordinates, throughout
one generic neighborhood. Thus the moving chain simplexes really cover the
whole simplex; no full-chain extension theorem is used. -/
theorem all_face_chains_cover_simplex_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ q : Fin (n + 1) → ℝ, IsSimplexPoint q →
        ∃ l : ℕ, l ≤ n + 1 ∧ ∃ t : Fin l → RowLabel m (n + 1) → SignType,
          ∃ w : Fin l → ℝ,
            (∀ i, (strictSignCell G (t i)).Nonempty) ∧
            (∀ i j, i < j → weakSignCell G (t i) ⊂ weakSignCell G (t j)) ∧
            IsSimplexPoint w ∧ q = weightedBelief w (fun i => cellBarycenter G (t i) e) := by
  obtain ⟨rb, hrb, hb⟩ := all_cell_barycenters_strict_radius hG
  obtain ⟨rs, hrs, hs⟩ := all_strict_cell_nonemptiness_radius hG
  obtain ⟨ri, hri, hi⟩ := all_weak_cell_inclusions_radius hG
  refine ⟨min rb (min rs ri), lt_min hrb (lt_min hrs hri), ?_⟩
  intro e hed q hq
  have heb : dist e 0 < rb := lt_of_lt_of_le hed (min_le_left _ _)
  have hes : dist e 0 < rs := lt_of_lt_of_le hed
    ((min_le_right _ _).trans (min_le_left _ _))
  have hei : dist e 0 < ri := lt_of_lt_of_le hed
    ((min_le_right _ _).trans (min_le_right _ _))
  have hcenter : ∀ s, (strictSignCell (perturbTable G e) s).Nonempty →
      cellBarycenter G s e ∈ strictSignCell (perturbTable G e) s :=
    fun s hn => hb e heb s ((hs e hes s).mp hn)
  let s := pointSignPattern (perturbTable G e) q
  have hqs : q ∈ strictSignCell (perturbTable G e) s := simplex_mem_strictSignCell _ q hq
  obtain ⟨l, t, w, htn, htchain, _, hw, hqrep⟩ :=
    weak_cell_covered_by_face_chains (perturbTable G e) (fun s => cellBarycenter G s e)
      hcenter s ⟨q, hqs⟩ q (strictSignCell_subset_weak _ s hqs)
  have hli := strict_chain_points_linearIndependent (perturbTable G e) t
    (fun i => cellBarycenter G (t i) e) (fun i => hcenter (t i) (htn i)) htchain
  have hlength : l ≤ n + 1 := by
    simpa only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank
  refine ⟨l, hlength, t, w, (fun i => (hs e hes (t i)).mp (htn i)), ?_, hw, hqrep⟩
  intro i j hij
  have hmove := htchain i j hij
  rw [Set.ssubset_def] at hmove ⊢
  exact ⟨(hi e hei (t i) (t j)).mp hmove.1,
    fun hrev => hmove.2 ((hi e hei (t j) (t i)).mpr hrev)⟩

#print axioms weak_cell_covered_by_face_chains
#print axioms all_face_chains_cover_simplex_radius

end KM.Geometry
