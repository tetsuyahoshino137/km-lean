import KM.OutputLabels

/-! Counting unclean midpoint labels, 260908main5.tex 1421–1423.
The proof uses the smallest and largest integer label rather than an
informal rounding estimate. -/
noncomputable section
open scoped BigOperators
namespace KM.OutputLabels
attribute [local instance] Classical.propDecidable

def midpoint (Q : ℕ) (n : ℕ) : ℝ := ((n : ℝ) + 1/2) / Q

theorem nearby_grid_count (Q : ℕ) (hQ : 0 < Q) (F γ : ℝ) (hγ : 0 ≤ γ)
    (s : Finset ℕ) (hs : ∀ n ∈ s, |midpoint Q n - F| ≤ γ) :
    (s.card : ℝ) ≤ 2*γ*Q + 1 := by
  classical
  by_cases hne : s.Nonempty
  · have hminmax := s.min'_le_max' hne
    have hsub : s ⊆ Finset.Icc (s.min' hne) (s.max' hne) := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩
    have hcardN : s.card ≤ s.max' hne + 1 - s.min' hne := by
      simpa only [Nat.card_Icc] using Finset.card_le_card hsub
    have hcast : (s.card : ℝ) ≤ (s.max' hne : ℝ) + 1 - s.min' hne := by
      have h := Nat.cast_le (α := ℝ).mpr hcardN
      simpa only [Nat.cast_sub (by omega : s.min' hne ≤ s.max' hne + 1),
        Nat.cast_add, Nat.cast_one] using h
    have hlo := (abs_le.mp (hs _ (s.min'_mem hne))).1
    have hhi := (abs_le.mp (hs _ (s.max'_mem hne))).2
    have hQr : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hspan : midpoint Q (s.max' hne) - midpoint Q (s.min' hne) ≤ 2*γ := by
      linarith
    have hspan' : ((s.max' hne : ℝ) - s.min' hne) / Q ≤ 2*γ := by
      convert hspan using 1 <;> unfold midpoint <;> ring
    have hspan'' := (div_le_iff₀ hQr).mp hspan'
    linarith
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

def nearMidpoints (Q : ℕ) (F γ : ℝ) : Finset (Fin Q) :=
  Finset.univ.filter (fun n => |midpoint Q n.val - F| ≤ γ)

theorem nearMidpoints_count (Q : ℕ) (hQ : 0 < Q) (F γ : ℝ) (hγ : 0 ≤ γ) :
    ((nearMidpoints Q F γ).card : ℝ) ≤ 2*γ*Q + 1 := by
  classical
  have h := nearby_grid_count Q hQ F γ hγ
    ((nearMidpoints Q F γ).image Fin.val) (by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      exact (Finset.mem_filter.mp hm).2)
  simpa only [Finset.card_image_of_injective _ Fin.val_injective] using h

def uncleanLabels {L : Type*} [Fintype L] (Q : ℕ) (F : L → ℝ) (γ : ℝ) :
    Finset (Fin Q) := Finset.univ.biUnion (fun l => nearMidpoints Q (F l) γ)

theorem mem_uncleanLabels {L : Type*} [Fintype L] (Q : ℕ) (F : L → ℝ)
    (γ : ℝ) (n : Fin Q) :
    n ∈ uncleanLabels Q F γ ↔ ∃ l, |midpoint Q n.val - F l| ≤ γ := by
  simp [uncleanLabels, nearMidpoints]

/-- A slightly sharper count than the final bound used in the manuscript. -/
theorem unclean_fraction_bound {L : Type*} [Fintype L] (Q : ℕ) (hQ : 0 < Q)
    (F : L → ℝ) (γ : ℝ) (hγ : 0 ≤ γ) :
    ((uncleanLabels Q F γ).card : ℝ) / Q ≤
      2 * Fintype.card L * γ + Fintype.card L / Q := by
  have hcountN := Finset.card_biUnion_le (s := Finset.univ)
    (t := fun l => nearMidpoints Q (F l) γ)
  have hcount : ((uncleanLabels Q F γ).card : ℝ) ≤
      ∑ l, ((nearMidpoints Q (F l) γ).card : ℝ) := by
    exact_mod_cast hcountN
  have hsum : (∑ l, ((nearMidpoints Q (F l) γ).card : ℝ)) ≤
      Fintype.card L * (2*γ*Q+1) := by
    calc
      (∑ l, ((nearMidpoints Q (F l) γ).card : ℝ)) ≤ ∑ _l : L, (2*γ*Q+1) :=
        Finset.sum_le_sum (fun l _ => nearMidpoints_count Q hQ (F l) γ hγ)
      _ = Fintype.card L * (2*γ*Q+1) := by simp; ring
  have hQr : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  apply (div_le_iff₀ hQr).mpr
  have heq : (2 * (Fintype.card L : ℝ) * γ + Fintype.card L / Q) * Q =
      Fintype.card L * (2*γ*Q+1) := by field_simp
  rw [heq]
  exact hcount.trans hsum

theorem unclean_fraction_paper_bound {L : Type*} [Fintype L] (Q : ℕ)
    (hQ : 0 < Q) (F : L → ℝ) (γ : ℝ) (hγ : 0 ≤ γ) :
    ((uncleanLabels Q F γ).card : ℝ) / Q ≤
      2 * Fintype.card L * γ + 2 * Fintype.card L / Q := by
  have h := unclean_fraction_bound Q hQ F γ hγ
  have hnonneg : 0 ≤ (Fintype.card L : ℝ) / Q := by positivity
  simp only [mul_div_assoc]
  linarith

#print axioms nearMidpoints_count
#print axioms unclean_fraction_paper_bound
end KM.OutputLabels
