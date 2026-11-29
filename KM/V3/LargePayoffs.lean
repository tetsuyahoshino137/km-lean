import KM.V3.LargeComponent
import KM.V3.ProofTargets

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

private theorem sum_originalAt (x : D.Full) (o : D.Original) (v : ℝ) :
    (∑ k : Fin D.N, ∑ s : Fin D.J, if D.originalAt x k s = o then v else 0) =
      if D.consistent x o then v else 0 := by
  rcases o with ⟨k, ξ, s⟩
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single s]
    · simp [originalAt, consistent]
    · intro t _ ht
      apply if_neg
      intro he
      exact ht (congrArg (fun w : D.Original => w.2.2) he)
    · simp
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro t _
    apply if_neg
    intro he
    exact hz (congrArg Sigma.fst he)
  · simp

private def scoreFor (σ : D.Strategy) (i : I) (ai : A i) (t : D.Profile) : ℝ :=
  ∑ c : Opp A i, D.g i (Geometry.insert i ai c) *
    ∏ j : {j : I // j ≠ i}, σ j.val (t j.val) (c j)

private theorem sum_threshold_scores (σ : D.Strategy) (x : D.Large) (i : I)
    (ai : A i) (k : Fin D.N) (s : Fin D.J) :
    (∑ r : {j : I // j ≠ i} → Fin D.J, D.scoreFor σ i ai (D.largeProfile ⟨x,i,k,s,r⟩)) =
      (D.J : ℝ) ^ (Fintype.card I - 1) * D.valueAtLarge σ x i ai := by
  unfold scoreFor
  rw [Finset.sum_comm]
  unfold valueAtLarge score
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hj (r : {j : I // j ≠ i} → Fin D.J) (j : {j : I // j ≠ i}) :
      D.largeProfile ⟨x,i,k,s,r⟩ j.val = D.threshold j.val x i j.property.symm (r j) := by
    simp [largeProfile, j.property]
  simp_rw [hj]
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (j : {j : I // j ≠ i}) (s : Fin D.J) =>
    σ j.val (D.threshold j.val x i j.property.symm s) (a j))]
  unfold phiHat
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ,
    Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq]
  field_simp [D.J_pos.ne']

theorem largeContributionStatement_proved : D.LargeContributionStatement := by
  intro _h σ _hσ i o ai
  let w := D.fullMass / ((D.N : ℝ) * (D.J : ℝ) ^ Fintype.card I)
  have hp : (D.J : ℝ) ^ Fintype.card I = (D.J : ℝ) ^ (Fintype.card I-1) * D.J := by
    rw [← pow_succ]
    congr 1
    have := D.hI
    omega
  have hprod (t : D.Profile) :
      (if t i = D.orig i o then D.pi2 t *
        (∑ a : Opp A i, D.payoff i (Geometry.insert i ai a) t *
          ∏ j : {j : I // j ≠ i}, σ j.val (t j.val) (a j)) else 0) =
      if D.largeSupport t then (if t i = D.orig i o then w * D.scoreFor σ i ai t else 0) else 0 := by
    by_cases ht : t i = D.orig i o
    · have hy (a : ActionProfile I A) : D.payoff i a t = D.g i a := by simp [payoff, ht, orig]
      simp only [ht, if_true, pi2, hy, scoreFor, w]
      split_ifs <;> simp
    · simp [ht]
  unfold numerator
  simp_rw [hprod]
  rw [D.sum_largeSupport, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hin (k : Fin D.N) (s : Fin D.J) (r : {j : I // j ≠ i} → Fin D.J) :
        D.largeProfile ⟨x,i,k,s,r⟩ i = D.orig i (D.originalAt x.val k s) := by simp [largeProfile]
    simp_rw [hin, orig, Sum.inl.injEq]
    have hh (k : Fin D.N) (s : Fin D.J) :
        (∑ r : {j : I // j ≠ i} → Fin D.J,
          if D.originalAt x.val k s = o then w * D.scoreFor σ i ai (D.largeProfile ⟨x,i,k,s,r⟩) else 0) =
        if D.originalAt x.val k s = o then w * (D.J : ℝ) ^ (Fintype.card I - 1) *
          D.valueAtLarge σ x i ai else 0 := by
      split_ifs <;> simp only [Finset.sum_const_zero, ← Finset.mul_sum, D.sum_threshold_scores, mul_assoc]
    simp_rw [hh, D.sum_originalAt]
    split_ifs
    · unfold w
      rw [hp]
      field_simp [D.J_pos.ne', D.N_pos.ne']
    · rfl
  · intro j _ hji
    apply Finset.sum_eq_zero
    rintro ⟨k,s,r⟩ _
    simp [largeProfile, hji.symm, threshold, orig]
  · simp

end KM.V3.Prior.Data
