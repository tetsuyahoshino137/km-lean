import KM.V3.PriorTargets

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem refMarginal_pos (o : D.Original) : 0 < D.refMarginal o := by
  have hN : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.N_pos
  have hJ : (0 : ℝ) < D.J := Nat.cast_pos.mpr D.J_pos
  unfold refMarginal
  positivity

theorem original_nonempty : Nonempty D.Original :=
  ⟨⟨⟨0, D.N_pos⟩, fun _ _ => ⟨0, D.J_pos⟩, ⟨0,D.J_pos⟩⟩⟩

theorem delta_pos_of_large (x : D.Large) : 0 < D.delta := by
  letI := D.original_nonempty
  have hn : Nonempty D.Large := ⟨x⟩
  rw [delta, if_pos hn]
  apply mul_pos (div_pos D.b_pos (Nat.cast_pos.mpr D.J_pos))
  obtain ⟨o, he⟩ := (Set.range_nonempty D.refMarginal).csInf_mem (Set.finite_range _)
  rw [← he]
  exact D.refMarginal_pos o

theorem delta_bound (o : D.Original) : 0 ≤ D.delta ∧ D.delta ≤ D.b / D.J * D.refMarginal o := by
  have hb := div_nonneg D.b_pos.le (Nat.cast_nonneg D.J)
  by_cases hn : Nonempty D.Large
  · exact ⟨(D.delta_pos_of_large (Classical.choice hn)).le, by
      rw [delta, if_pos hn]
      exact mul_le_mul_of_nonneg_left (csInf_le (Set.finite_range _).bddBelow ⟨o,rfl⟩) hb⟩
  · simp only [delta, if_neg hn, le_refl, true_and]
    exact mul_nonneg hb (D.refMarginal_pos o).le

def comparisonProfile (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J) (l : Cut A j)
    (tj : D.Ty j) : D.Profile :=
  Function.update (Function.update (fun k => D.commit k (D.designatedZero k)) j tj)
    i (D.compare i x j hj r l)

theorem comparisonSupport_profile (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J)
    (l : Cut A j) (tj : D.Ty j) (ht : (∃ o, D.consistent x.val o ∧ tj = D.orig j o) ∨
      tj = D.threshold j x i hj.symm r) :
    D.comparisonSupport (D.comparisonProfile i j hj x r l tj) := by
  refine ⟨i,j,hj,x,r,l, ?_, ?_, ?_⟩
  · simp [comparisonProfile]
  · simpa [comparisonProfile, Function.update_of_ne hj] using ht
  · intro k hki hkj
    simp [comparisonProfile, Function.update_of_ne hki, Function.update_of_ne hkj]

theorem support_nonempty_of_large (x : D.Large) : Nonempty {t : D.Profile // D.comparisonSupport t} := by
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp D.hI
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  let r : Fin D.J := ⟨0,D.J_pos⟩
  let l : Cut A j := ⟨0,by have := D.hA j; omega⟩
  exact ⟨_, D.comparisonSupport_profile i j hij.symm x r l _ (Or.inr rfl)⟩

theorem kappa_pos (x : D.Large) : 0 < D.kappa := by
  letI := D.support_nonempty_of_large x
  exact div_pos (D.delta_pos_of_large x) (Nat.cast_pos.mpr Fintype.card_pos)

theorem total_pi3 : (∑ t, D.pi3 t) = D.delta := by
  classical
  letI : Nonempty D.Profile := ⟨fun i => D.commit i (D.designatedZero i)⟩
  let B := {t : D.Profile // D.comparisonSupport t}
  have hsum : (∑ t, D.pi3 t) = (Fintype.card B : ℝ) * D.kappa := by
    unfold pi3
    rw [← Finset.sum_filter]
    simp [B, Fintype.card_subtype]
  rw [hsum]
  by_cases hn : Nonempty D.Large
  · letI : Nonempty B := D.support_nonempty_of_large (Classical.choice hn)
    have hne : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    change _ * (D.delta / (Fintype.card B : ℝ)) = _
    field_simp
  · simp [kappa, delta, hn]

end KM.V3.Prior.Data
