import KM.CellBarycenters

/-! Supporting rows separate proper nested cells. Consequently strict-cell
points along a face chain are linearly (hence affinely) independent. This is
the independence part of the barycentric-subdivision argument; coverage and
compatibility of all simplexes are separate obligations. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

theorem exact_sign_of_weak_sign {s t : SignType} {x : ℝ}
    (hs : SignType.sign x = s) (ht : weakSignConstraint t x) : s = .zero ∨ s = t := by
  cases s <;> cases t <;>
    simp_all [weakSignConstraint, sign_eq_neg_one_iff, sign_eq_one_iff, sign_eq_zero_iff] <;>
    linarith

theorem proper_cell_supporting_row {m k : ℕ} (H : PayoffMatrix m k)
    (s t : RowLabel m k → SignType) (hs : (strictSignCell H s).Nonempty)
    (hst : weakSignCell H s ⊂ weakSignCell H t) {q : Fin k → ℝ}
    (hq : q ∈ strictSignCell H t) :
    ∃ r : RowLabel m k,
      (∀ x ∈ weakSignCell H s, dotProduct (evaluatedRow H r) x = 0) ∧
      dotProduct (evaluatedRow H r) q ≠ 0 := by
  have hne : s ≠ t := by
    intro heq
    subst t
    exact (Set.ssubset_iff_subset_ne.mp hst).2 rfl
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  obtain ⟨x, hx⟩ := hs
  have hxt := hst.subset (strictSignCell_subset_weak H s hx)
  have hsr : s r = .zero :=
    (exact_sign_of_weak_sign (hx.2 r) (hxt.2 r)).resolve_right hr
  have htr : t r ≠ .zero := by intro h; exact hr (hsr.trans h.symm)
  refine ⟨r, ?_, ?_⟩
  · intro y hy
    simpa only [hsr, weakSignConstraint] using hy.2 r
  · intro hzero
    exact htr (by simpa [hzero] using (hq.2 r).symm)

/-- Normalization makes these chain points linearly independent already in
the ambient coordinate space. No dimension/rank hypothesis is assumed. -/
theorem strict_chain_points_linearIndependent {m k l : ℕ} (H : PayoffMatrix m k)
    (s : Fin l → RowLabel m k → SignType) (b : Fin l → Fin k → ℝ)
    (hb : ∀ i, b i ∈ strictSignCell H (s i))
    (hchain : ∀ i j : Fin l, i < j → weakSignCell H (s i) ⊂ weakSignCell H (s j)) :
    LinearIndependent ℝ b := by
  induction l with
  | zero => exact linearIndependent_empty_type
  | succ l ih =>
    have hinit : LinearIndependent ℝ (Fin.init b) :=
      ih (Fin.init s) (Fin.init b) (fun i => hb i.castSucc)
        (fun i j hij => hchain i.castSucc j.castSucc hij)
    have hnot : b (Fin.last l) ∉ Submodule.span ℝ (Set.range (Fin.init b)) := by
      cases l with
      | zero =>
        simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
        intro hzero
        have hzero' : b 0 = 0 := by simpa only [Fin.last_zero] using hzero
        have hsum := (hb (Fin.last 0)).1.2
        simp [hzero'] at hsum
      | succ p =>
        let i : Fin (p + 2) := (Fin.last p).castSucc
        let j : Fin (p + 2) := Fin.last (p + 1)
        have hij : i < j := Fin.castSucc_lt_last _
        obtain ⟨r, hrzero, hrnonzero⟩ := proper_cell_supporting_row H (s i) (s j)
          ⟨b i, hb i⟩ (hchain i j hij) (hb j)
        let f : (Fin k → ℝ) →ₗ[ℝ] ℝ := dotProductEquiv ℝ (Fin k) (evaluatedRow H r)
        have hspan : Submodule.span ℝ (Set.range (Fin.init b)) ≤ LinearMap.ker f := by
          apply Submodule.span_le.mpr
          rintro x ⟨a, rfl⟩
          change dotProduct (evaluatedRow H r) (b a.castSucc) = 0
          apply hrzero
          have hle : a.castSucc ≤ i := by
            change a.val ≤ p
            omega
          rcases hle.eq_or_lt with heq | hlt
          · simpa only [heq] using strictSignCell_subset_weak H (s a.castSucc) (hb a.castSucc)
          · exact (hchain a.castSucc i hlt).subset
              (strictSignCell_subset_weak H (s a.castSucc) (hb a.castSucc))
        intro h
        exact hrnonzero (hspan h)
    have h := linearIndependent_fin_snoc.mpr ⟨hinit, hnot⟩
    simpa only [Fin.snoc_init_self] using h

theorem strict_chain_points_affineIndependent {m k l : ℕ} (H : PayoffMatrix m k)
    (s : Fin l → RowLabel m k → SignType) (b : Fin l → Fin k → ℝ)
    (hb : ∀ i, b i ∈ strictSignCell H (s i))
    (hchain : ∀ i j : Fin l, i < j → weakSignCell H (s i) ⊂ weakSignCell H (s j)) :
    AffineIndependent ℝ b := by
  rw [affineIndependent_iff]
  intro F w hw hsum i hi
  exact (linearIndependent_iff'.mp (strict_chain_points_linearIndependent H s b hb hchain))
    F w hsum i hi

theorem all_barycentric_chains_independent_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ l : ℕ, ∀ s : Fin l → RowLabel m (n + 1) → SignType,
        (∀ i, (strictSignCell G (s i)).Nonempty) →
        (∀ i j, i < j → weakSignCell G (s i) ⊂ weakSignCell G (s j)) →
        LinearIndependent ℝ (fun i => cellBarycenter G (s i) e) := by
  obtain ⟨rb, hrb, hb⟩ := all_cell_barycenters_strict_radius hG
  obtain ⟨ri, hri, hi⟩ := all_weak_cell_inclusions_radius hG
  refine ⟨min rb ri, lt_min hrb hri, ?_⟩
  intro e hed l s hn hc
  have heb : dist e 0 < rb := lt_of_lt_of_le hed (min_le_left _ _)
  have hei : dist e 0 < ri := lt_of_lt_of_le hed (min_le_right _ _)
  apply strict_chain_points_linearIndependent (perturbTable G e) s
    (fun i => cellBarycenter G (s i) e) (fun i => hb e heb (s i) (hn i))
  intro i j hij
  have hbase := hc i j hij
  rw [Set.ssubset_def] at hbase ⊢
  exact ⟨(hi e hei (s i) (s j)).mpr hbase.1,
    fun hrev => hbase.2 ((hi e hei (s j) (s i)).mp hrev)⟩

#print axioms strict_chain_points_linearIndependent
#print axioms all_barycentric_chains_independent_radius

end KM.Geometry
