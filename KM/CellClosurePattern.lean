import KM.ChainCorrection

/-! Every nonempty weak cell is the closure of one nonempty exact-sign cell.
This resolves the nonempty-intersection clause at `lem:isotopy` line 1253
without assuming that the original weak sign pattern has a nonempty strict cell. -/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace KM.Geometry

def exactCellPattern {m k : ℕ} (H : PayoffMatrix m k) (s : RowLabel m k → SignType) :
    RowLabel m k → SignType :=
  fun r => if ∀ q ∈ weakSignCell H s, dotProduct (evaluatedRow H r) q = 0 then .zero else s r

theorem weakSignConstraint_zero (s : SignType) : weakSignConstraint s 0 := by
  cases s <;> simp [weakSignConstraint]

theorem exactCellPattern_weak_eq {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) : weakSignCell H (exactCellPattern H s) = weakSignCell H s := by
  ext q
  constructor
  · intro hq
    refine ⟨hq.1, ?_⟩
    intro r
    have h := hq.2 r
    unfold exactCellPattern at h
    split_ifs at h with hz
    · have hzero : dotProduct (evaluatedRow H r) q = 0 := h
      rw [hzero]
      exact weakSignConstraint_zero (s r)
    · exact h
  · intro hq
    refine ⟨hq.1, ?_⟩
    intro r
    unfold exactCellPattern
    split_ifs with hz
    · exact hz q hq
    · exact hq.2 r

theorem exactCellPattern_strict_nonempty {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) (hn : (weakSignCell H s).Nonempty) :
    (strictSignCell H (exactCellPattern H s)).Nonempty := by
  have hn' : (weakSignCell H (exactCellPattern H s)).Nonempty := by
    rwa [exactCellPattern_weak_eq]
  have hw : ∀ r, ∃ q ∈ weakSignCell H (exactCellPattern H s),
      SignType.sign (dotProduct (evaluatedRow H r) q) = exactCellPattern H s r := by
    intro r
    by_cases hz : ∀ q ∈ weakSignCell H s, dotProduct (evaluatedRow H r) q = 0
    · obtain ⟨q, hq⟩ := hn
      refine ⟨q, ?_, ?_⟩
      · rwa [exactCellPattern_weak_eq]
      · rw [show exactCellPattern H s r = .zero from if_pos hz, hz q hq]
        exact sign_zero
    · push_neg at hz
      obtain ⟨q, hq, hqnonzero⟩ := hz
      refine ⟨q, ?_, ?_⟩
      · rwa [exactCellPattern_weak_eq]
      · have hnzero : ¬ ∀ q ∈ weakSignCell H s, dotProduct (evaluatedRow H r) q = 0 :=
          fun h => hqnonzero (h q hq)
        simp only [exactCellPattern, if_neg hnzero]
        by_contra hsign
        exact hqnonzero (weakSignConstraint_zero_of_not_sign (hq.2 r) hsign)
  obtain ⟨q, hq, hsign⟩ := finite_strict_witnesses H (exactCellPattern H s) Finset.univ hn'
    (fun r _ => hw r)
  exact ⟨q, hq.1, fun r => hsign r (Finset.mem_univ r)⟩

theorem nonempty_weak_cell_is_strict_closure {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) (hn : (weakSignCell H s).Nonempty) :
    (strictSignCell H (exactCellPattern H s)).Nonempty ∧
      closure (strictSignCell H (exactCellPattern H s)) = weakSignCell H s := by
  have h := exactCellPattern_strict_nonempty H s hn
  exact ⟨h, (closure_strictSignCell_eq_weak H _ h).trans (exactCellPattern_weak_eq H s)⟩

theorem nonempty_weak_cell_inter_is_strict_closure {m k : ℕ} (H : PayoffMatrix m k)
    (s t : RowLabel m k → SignType) (hn : (weakSignCell H s ∩ weakSignCell H t).Nonempty) :
    ∃ u : RowLabel m k → SignType, (strictSignCell H u).Nonempty ∧
      closure (strictSignCell H u) = weakSignCell H s ∩ weakSignCell H t := by
  rw [weakSignCell_inter] at hn ⊢
  exact ⟨_, nonempty_weak_cell_is_strict_closure H _ hn⟩

theorem strictSignCell_disjoint {m k : ℕ} (H : PayoffMatrix m k)
    {s t : RowLabel m k → SignType} (hst : s ≠ t) :
    Disjoint (strictSignCell H s) (strictSignCell H t) := by
  apply Set.disjoint_left.mpr
  intro q hs ht
  exact hst (funext fun r => (hs.2 r).symm.trans (ht.2 r))

theorem simplex_mem_strictSignCell {m k : ℕ} (H : PayoffMatrix m k)
    (q : Fin k → ℝ) (hq : IsSimplexPoint q) :
    q ∈ strictSignCell H (fun r => SignType.sign (dotProduct (evaluatedRow H r) q)) := ⟨hq, fun _ => rfl⟩

theorem nonempty_strictSignCell_admissible {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) (hn : (strictSignCell H s).Nonempty) : AdmissibleSignPattern s := by
  obtain ⟨q, hq⟩ := hn
  constructor
  · intro c hc
    have hs := hq.2 (Sum.inl c)
    have hneg : q c < 0 := by
      have h : SignType.sign (q c) = .neg := by simpa [evaluatedRow, dotProduct, hc] using hs
      exact sign_eq_neg_one_iff.mp h
    exact (not_lt_of_ge (hq.1.1 c)) hneg
  · have h := hq.2 (Sum.inr (Sum.inr ()))
    simpa [evaluatedRow, dotProduct, hq.1.2] using h.symm

#print axioms nonempty_weak_cell_inter_is_strict_closure

end KM.Geometry
