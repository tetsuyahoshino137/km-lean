import KM.RayBoundary

/-! Boundary sign cells are proper faces and strictly decrease the finite
number of vertices. These are concrete induction parameters for subdivision. -/

noncomputable section

namespace KM.Geometry

def pointSignPattern {m k : ℕ} (H : PayoffMatrix m k) (q : Fin k → ℝ) :
    RowLabel m k → SignType := fun r => SignType.sign (dotProduct (evaluatedRow H r) q)

theorem pointSignPattern_weak_subset {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) {q : Fin k → ℝ} (hq : q ∈ weakSignCell H s) :
    weakSignCell H (pointSignPattern H q) ⊆ weakSignCell H s := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro r
  have hp := exact_sign_of_weak_sign (s := pointSignPattern H q r) rfl (hq.2 r)
  rcases hp with hz | heq
  · have hx0 : dotProduct (evaluatedRow H r) x = 0 := by
      simpa only [hz, weakSignConstraint] using hx.2 r
    rw [hx0]
    exact weakSignConstraint_zero (s r)
  · simpa only [heq] using hx.2 r

theorem boundary_point_proper_face {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) (hn : (strictSignCell H s).Nonempty)
    {q : Fin k → ℝ} (hq : q ∈ weakSignCell H s) (hnot : q ∉ strictSignCell H s) :
    weakSignCell H (pointSignPattern H q) ⊂ weakSignCell H s := by
  rw [Set.ssubset_def]
  refine ⟨pointSignPattern_weak_subset H s hq, ?_⟩
  intro hrev
  obtain ⟨b, hb⟩ := hn
  have hb' := hrev (strictSignCell_subset_weak H s hb)
  apply hnot
  refine ⟨hq.1, ?_⟩
  intro r
  have hs := exact_sign_of_weak_sign (hb.2 r) (hb'.2 r)
  have ht := exact_sign_of_weak_sign (s := pointSignPattern H q r) rfl (hq.2 r)
  change pointSignPattern H q r = s r
  rcases ht with ht0 | hteq
  · rcases hs with hs0 | hseq
    · exact ht0.trans hs0.symm
    · exact hseq.symm
  · exact hteq

theorem weak_cell_inclusion_isExtreme {m k : ℕ} (H : PayoffMatrix m k)
    (s t : RowLabel m k → SignType) (hst : weakSignCell H s ⊆ weakSignCell H t) :
    IsExtreme ℝ (weakSignCell H t) (weakSignCell H s) := by
  have h := weakSignCell_inter_isExtreme H t s
  rwa [Set.inter_eq_right.mpr hst] at h

theorem proper_weak_cell_fewer_vertices {m n : ℕ} (H : PayoffMatrix m (n + 1))
    (s t : RowLabel m (n + 1) → SignType) (hst : weakSignCell H s ⊂ weakSignCell H t) :
    ((weakSignCell H s).extremePoints ℝ).ncard < ((weakSignCell H t).extremePoints ℝ).ncard := by
  have hsub := (weak_cell_inclusion_isExtreme H s t hst.subset).extremePoints_subset_extremePoints
  have hne : (weakSignCell H s).extremePoints ℝ ≠ (weakSignCell H t).extremePoints ℝ := by
    intro heq
    have hcell : weakSignCell H s = weakSignCell H t := by
      rw [← weakSignCell_convexHull_extremePoints H s, heq, weakSignCell_convexHull_extremePoints H t]
    exact (Set.ssubset_iff_subset_ne.mp hst).2 hcell
  exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    (weakSignCell_extremePoints_finite H t)

#print axioms proper_weak_cell_fewer_vertices

end KM.Geometry
