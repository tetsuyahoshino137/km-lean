import KM.V3.PriorTargets

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem sum_consistent (x : D.Full) (f : D.Original → ℝ) :
    (∑ o : D.Original, if D.consistent x o then f o else 0) =
      ∑ k : Fin D.N, ∑ s : Fin D.J, f (D.originalAt x k s) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [consistent, originalAt]
  rw [Finset.sum_eq_single (Comparison.prefix (Nat.le_of_lt k.isLt) x)]
  · simp
  · intro z _ hz
    exact if_neg (Ne.symm hz)
  · simp

theorem consistent_const (x : D.Full) (w : ℝ) :
    (∑ o : D.Original, if D.consistent x o then w else 0) = (D.N : ℝ) * D.J * w := by
  rw [D.sum_consistent x (fun _ => w)]
  simp [mul_assoc]

theorem lambda_isProbability (x : D.Small) (j : I) (hβ : IsProbability (biasMass D.b D.nu x.val j)) :
    IsProbability (D.lambda x j) := by
  constructor
  · intro tj
    rcases tj with o | a | u | v
    · change 0 ≤ if D.consistent x.val o then (1 - D.b) / ((D.N : ℝ) * D.J) else 0
      split_ifs
      · exact div_nonneg (by linarith [D.b_lt_half]) (by positivity)
      · rfl
    · exact mul_nonneg D.b_pos.le (hβ.1 a)
    · rfl
    · rfl
  · change (∑ t : D.Original ⊕ (A j ⊕ (D.Thr j ⊕ D.Cmp j)), D.lambda x j t) = 1
    simp only [Fintype.sum_sum_type, lambda, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
      hβ.2, mul_one]
    rw [D.consistent_const]
    field_simp [D.N_pos.ne', D.J_pos.ne']
    ring

theorem total_pi1_of_bias (hb : ∀ (x : D.Small) (j : I), IsProbability (biasMass D.b D.nu x.val j)) :
    (∑ t, D.pi1 t) = D.ProbSmall / (1 - D.b) := by
  letI : ∀ i, Fintype (D.Ty i) := fun i => inferInstance
  unfold pi1 ProbSmall
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  simp only [(D.lambda_isProbability x _ (hb x _)).2, Finset.prod_const_one, mul_one]

end KM.V3.Prior.Data
