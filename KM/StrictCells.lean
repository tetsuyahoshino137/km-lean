import KM.CellFaces

/-! Strict-cell nonemptiness from vertex witnesses, as at `lem:isotopy` 1251.
This supplies the nonemptiness premise for the closure theorem without assuming
any polytope or cell-decomposition interface. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

theorem weakSignConstraint_zero_of_not_sign {s : SignType} {x : ℝ}
    (hx : weakSignConstraint s x) (hn : SignType.sign x ≠ s) : x = 0 := by
  cases s with
  | neg =>
    have h : ¬ x < 0 := fun h => hn (sign_neg h)
    exact le_antisymm hx (not_lt.mp h)
  | zero => exact hx
  | pos =>
    have h : ¬ 0 < x := fun h => hn (sign_pos h)
    exact le_antisymm (not_lt.mp h) hx

/-- Finitely many strict linear constraints can be witnessed separately
inside one weak cell and then satisfied simultaneously by repeated midpoints. -/
theorem finite_strict_witnesses {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) (F : Finset (RowLabel m k))
    (hn : (weakSignCell H s).Nonempty)
    (hw : ∀ r ∈ F, ∃ q ∈ weakSignCell H s,
      SignType.sign (dotProduct (evaluatedRow H r) q) = s r) :
    ∃ q ∈ weakSignCell H s,
      ∀ r ∈ F, SignType.sign (dotProduct (evaluatedRow H r) q) = s r := by
  classical
  induction F using Finset.induction with
  | empty =>
    obtain ⟨q, hq⟩ := hn
    exact ⟨q, hq, by simp⟩
  | @insert r F hr ih =>
    obtain ⟨x, hx, hxsign⟩ := ih (fun r hr => hw r (Finset.mem_insert_of_mem hr))
    obtain ⟨y, hy, hysign⟩ := hw r (Finset.mem_insert_self _ _)
    refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
      (weakSignCell_convex H s) hx hy (by norm_num) (by norm_num) (by norm_num), ?_⟩
    intro r' hr'
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rcases Finset.mem_insert.mp hr' with rfl | hr'
    · exact strictSignConstraint_combination (s r') (hx.2 r') hysign
        (by norm_num) (by norm_num)
    · rw [add_comm]
      exact strictSignConstraint_combination (s r') (hy.2 r') (hxsign r' hr')
        (by norm_num) (by norm_num)

theorem strict_sign_witness_extreme {m n : ℕ} (H : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) {q : Fin (n + 1) → ℝ}
    (hq : q ∈ weakSignCell H s) (r : RowLabel m (n + 1))
    (hsign : SignType.sign (dotProduct (evaluatedRow H r) q) = s r) :
    ∃ v ∈ (weakSignCell H s).extremePoints ℝ,
      SignType.sign (dotProduct (evaluatedRow H r) v) = s r := by
  obtain ⟨v₀, hv₀⟩ := (weakSignCell_compact H s).extremePoints_nonempty ⟨q, hq⟩
  by_contra! hn
  have hvzero : ∀ v ∈ (weakSignCell H s).extremePoints ℝ,
      dotProduct (evaluatedRow H r) v = 0 := by
    intro v hv
    exact weakSignConstraint_zero_of_not_sign (hv.1.2 r) (hn v hv)
  have hc : Convex ℝ {v : Fin (n + 1) → ℝ | dotProduct (evaluatedRow H r) v = 0} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp only [Set.mem_setOf_eq] at hx hy
    simp [hx, hy]
  have hsubset : weakSignCell H s ⊆
      {v | dotProduct (evaluatedRow H r) v = 0} := by
    rw [← weakSignCell_convexHull_extremePoints H s]
    exact convexHull_min hvzero hc
  have hqzero : dotProduct (evaluatedRow H r) q = 0 := hsubset hq
  have hs0 : s r = .zero := by simpa [hqzero] using hsign.symm
  exact hn v₀ hv₀ (by simp [hvzero v₀ hv₀, hs0])

theorem strictSignCell_nonempty_iff_vertex_witnesses {m n : ℕ}
    (H : PayoffMatrix m (n + 1)) (s : RowLabel m (n + 1) → SignType) :
    (strictSignCell H s).Nonempty ↔
      (weakSignCell H s).Nonempty ∧
      ∀ r, ∃ v ∈ (weakSignCell H s).extremePoints ℝ,
        SignType.sign (dotProduct (evaluatedRow H r) v) = s r := by
  constructor
  · rintro ⟨q, hq⟩
    have hw := strictSignCell_subset_weak H s hq
    exact ⟨⟨q, hw⟩, fun r => strict_sign_witness_extreme H s hw r (hq.2 r)⟩
  · rintro ⟨hn, hv⟩
    obtain ⟨q, hq, hs⟩ := finite_strict_witnesses H s Finset.univ hn
      (fun r _ => by obtain ⟨v, hv, hsign⟩ := hv r; exact ⟨v, hv.1, hsign⟩)
    exact ⟨q, hq.1, fun r => hs r (Finset.mem_univ r)⟩

theorem all_strict_cell_nonemptiness_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ s : RowLabel m (n + 1) → SignType,
        ((strictSignCell (perturbTable G e) s).Nonempty ↔ (strictSignCell G s).Nonempty) := by
  obtain ⟨ri, hri, hi⟩ := all_candidate_cell_incidence_radius hG
  obtain ⟨rs, hrs, hs⟩ := all_candidate_signs_radius hG
  refine ⟨min ri rs, lt_min hri hrs, ?_⟩
  intro e hed s
  have hei : dist e 0 < ri := lt_of_lt_of_le hed (min_le_left _ _)
  have hes : dist e 0 < rs := lt_of_lt_of_le hed (min_le_right _ _)
  constructor
  · rintro ⟨q, hq⟩
    have hqw := strictSignCell_subset_weak (perturbTable G e) s hq
    have hv : ∀ r, ∃ v ∈ weakSignCell G s,
        SignType.sign (dotProduct (evaluatedRow G r) v) = s r := by
      intro r
      obtain ⟨v, hv, hvsign⟩ := strict_sign_witness_extreme (perturbTable G e) s hqw r (hq.2 r)
      obtain ⟨B, rfl⟩ := extreme_eq_base_candidate G e s hv
      exact ⟨affineCandidate G B.val 0, (hi e hei B s).mp hv.1,
        (hs e hes B r).symm.trans hvsign⟩
    obtain ⟨q₀, hq₀, _⟩ := hv (Sum.inr (Sum.inr ()))
    obtain ⟨v, hv, hvsign⟩ := finite_strict_witnesses G s Finset.univ ⟨q₀, hq₀⟩
      (fun r _ => hv r)
    exact ⟨v, hv.1, fun r => hvsign r (Finset.mem_univ r)⟩
  · rintro ⟨q, hq⟩
    have hqw := strictSignCell_subset_weak G s hq
    have hv : ∀ r, ∃ v ∈ weakSignCell (perturbTable G e) s,
        SignType.sign (dotProduct (evaluatedRow (perturbTable G e) r) v) = s r := by
      intro r
      obtain ⟨v, hv, hvsign⟩ := strict_sign_witness_extreme G s hqw r (hq.2 r)
      obtain ⟨B, rfl⟩ := extreme_eq_candidate G s hv
      exact ⟨affineCandidate G B.val e, (hi e hei B s).mpr hv.1,
        (hs e hes B r).trans hvsign⟩
    obtain ⟨q₀, hq₀, _⟩ := hv (Sum.inr (Sum.inr ()))
    obtain ⟨v, hv, hvsign⟩ := finite_strict_witnesses (perturbTable G e) s Finset.univ ⟨q₀, hq₀⟩
      (fun r _ => hv r)
    exact ⟨v, hv.1, fun r => hvsign r (Finset.mem_univ r)⟩

#print axioms strictSignCell_nonempty_iff_vertex_witnesses
#print axioms all_strict_cell_nonemptiness_radius

end KM.Geometry
