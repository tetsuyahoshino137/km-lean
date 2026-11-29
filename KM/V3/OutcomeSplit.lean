import KM.V3.ProofTargets
import KM.V3.SignalComponent
import KM.V3.SmallComponent

noncomputable section
open scoped BigOperators
open Classical
namespace KM.V3.Prior.Data

open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

include D in
theorem other_player (i : I) : ∃ j : I, j ≠ i := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp D.hI
  exact exists_ne i

theorem pi_eq_pi1_on_original (t : D.Profile) (ht : t ∈ D.originalEvent) : D.pi t = D.pi1 t := by
  have h2 : ¬D.largeSupport t := by
    rintro ⟨x, i, o, _, _, h⟩
    obtain ⟨j, hji⟩ := D.other_player i
    obtain ⟨r, hr⟩ := h ⟨j, hji⟩
    obtain ⟨u, hu⟩ := ht j
    cases hu.symm.trans hr
  have h3 : ¬D.comparisonSupport t := by
    rintro ⟨i, j, hji, x, r, l, hi, _⟩
    obtain ⟨u, hu⟩ := ht i
    cases hu.symm.trans hi
  have h4 : ¬∃ i o c, D.signalSupport t i o c := by
    rintro ⟨i, o, c, _, h⟩
    obtain ⟨j, hji⟩ := D.other_player i
    obtain ⟨u, hu⟩ := ht j
    cases hu.symm.trans (h ⟨j, hji⟩)
  simp [pi, pi2, pi3, h2, h3, D.signalFormulaStatement_proved.2 t h4]

def meanOriginal (w : ∀ i, D.Ty i → ℝ) (x : D.Full) (j : I) : ℝ :=
  (∑ k : Fin D.N, ∑ s : Fin D.J, w j (D.orig j (D.originalAt x k s))) / ((D.N : ℝ) * D.J)

private theorem sum_original_lambda (w : ∀ i, D.Ty i → ℝ) (x : D.Small) (j : I) :
    (∑ u : D.Ty j, if D.isOriginal j u then D.lambda x j u * w j u else 0) =
      (1 - D.b) * D.meanOriginal w x.val j := by
  rw [Fintype.sum_sum_type]
  have right (u : A j ⊕ D.Thr j ⊕ D.Cmp j) : ¬ D.isOriginal j (.inr u) := by simp [isOriginal, orig]
  have left (o : D.Original) : D.isOriginal j (.inl o) := ⟨o, rfl⟩
  simp only [right, left, if_true, if_false, Finset.sum_const_zero, add_zero]
  change (∑ o : D.Original, (if D.consistent x.val o then _ else 0) * w j (D.orig j o)) = _
  simp_rw [ite_mul, zero_mul]
  calc
    _ = ∑ k : Fin D.N, ∑ s : Fin D.J, ((1 - D.b) / ((D.N : ℝ) * D.J)) *
        w j (D.orig j (D.originalAt x.val k s)) := D.sum_consistent _ _
    _ = _ := by simp [meanOriginal, Finset.mul_sum, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

theorem sum_original_weighted (w : ∀ i, D.Ty i → ℝ) :
    (∑ t : D.Profile, if t ∈ D.originalEvent then D.pi t * ∏ i, w i (t i) else 0) =
      (1 - D.b) ^ (Fintype.card I - 1) * ∑ x : D.Small, D.fullMass * ∏ i, D.meanOriginal w x.val i := by
  letI : ∀ i, Fintype (D.Ty i) := fun i => inferInstance
  let F (x : D.Small) (i : I) (u : D.Ty i) :=
    if D.isOriginal i u then D.lambda x i u * w i u else 0
  have hp (x : D.Small) (t : D.Profile) :
      (∏ i, F x i (t i)) = if t ∈ D.originalEvent then (∏ i, D.lambda x i (t i)) * ∏ i, w i (t i) else 0 := by
    by_cases ht : t ∈ D.originalEvent
    · simp only [if_pos ht, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => if_pos (ht i)
    · rw [if_neg ht]
      change ¬∀ i, D.isOriginal i (t i) at ht
      obtain ⟨i, hi⟩ := not_forall.mp ht
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hterm (t : D.Profile) :
      (if t ∈ D.originalEvent then D.pi t * ∏ i, w i (t i) else 0) =
        ∑ x : D.Small, D.fullMass / (1 - D.b) * ∏ i, F x i (t i) := by
    simp_rw [hp]
    by_cases ht : t ∈ D.originalEvent
    · simp only [if_pos ht, D.pi_eq_pi1_on_original t ht, pi1, Finset.sum_mul, mul_assoc]
    · simp [ht]
  have hfactor : (1 - D.b) ^ Fintype.card I / (1 - D.b) = (1 - D.b) ^ (Fintype.card I - 1) := by
    have hn := D.hI
    have h := pow_succ (1 - D.b) (Fintype.card I - 1)
    rw [show Fintype.card I - 1 + 1 = Fintype.card I by omega] at h
    rw [h, mul_div_cancel_right₀ _ (by linarith [D.b_lt_half] : 1 - D.b ≠ 0)]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  simp only [F, D.sum_original_lambda, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← hfactor]
  ring

theorem outcomeSplitStatement_proved : D.OutcomeSplitStatement := by
  intro h σ a
  let w (i : I) (u : D.Ty i) := σ i u (a i)
  have horig := D.sum_original_weighted w
  let term (t : D.Profile) := D.priorMass t * ∏ i, w i (t i)
  have heq (t : D.Profile) : term t =
      (if t ∈ D.originalEvent then D.pi t * ∏ i, w i (t i) else 0) / D.totalMass +
      (if t ∈ D.originalEvent then 0 else term t) := by
    by_cases ht : t ∈ D.originalEvent <;> simp [ht, term, priorMass]
    ring
  change (∑' t : D.Profile, term t) = _
  rw [tsum_fintype]
  calc
    _ = ∑ t : D.Profile, ((if t ∈ D.originalEvent then D.pi t * ∏ i, w i (t i) else 0) / D.totalMass +
        (if t ∈ D.originalEvent then 0 else term t)) := Finset.sum_congr rfl fun t _ => heq t
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, horig]
      congr 1
      exact mul_div_right_comm _ _ _

end KM.V3.Prior.Data
