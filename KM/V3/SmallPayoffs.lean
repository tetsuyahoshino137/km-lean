import KM.V3.Mixture
import KM.V3.SmallComponent
import KM.V3.Commitment

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

/-- Summing over a product with one fixed coordinate. -/
private theorem sum_fixed_product {T : I → Type} [∀ j, Fintype (T j)]
    (i : I) (u : T i) (f : T i → ℝ) (q : ∀ j : {j : I // j ≠ i}, T j → ℝ) :
    (∑ t : ∀ j, T j, if t i = u then f (t i) * ∏ j : {j : I // j ≠ i}, q j (t j) else 0) =
      f u * ∏ j : {j : I // j ≠ i}, ∑ z : T j, q j z := by
  let e := Equiv.piSplitAt i T
  let g : T i × (∀ j : {j : I // j ≠ i}, T j) → ℝ :=
    fun t => if t.1 = u then f t.1 * ∏ j, q j (t.2 j) else 0
  change (∑ t, g (e t)) = _
  rw [e.sum_comp, Fintype.sum_prod_type]
  have ht (z : T i) : (∑ v, g (z,v)) =
      if z = u then f z * ∏ j : {j : I // j ≠ i}, ∑ y : T j, q j y else 0 := by
    by_cases h : z = u
    · simp only [g, if_pos h, ← Finset.mul_sum]
      rw [← Fintype.prod_sum]
    · simp [g, h]
  simp_rw [ht]
  simp

theorem lambda_action (h : D.Valid) (σ : D.Strategy) (hσ : (D.elaboration h).IsBNE σ)
    (x : D.Small) (j : I) (a : A j) :
    (∑ tj : D.Ty j, D.lambda x j tj * σ j tj a) = phi D.b (D.X σ x.val) j a := by
  rw [D.mixtureStatement_proved x j σ a]
  change (∑ t : D.Original ⊕ (A j ⊕ (D.Thr j ⊕ D.Cmp j)), D.lambda x j t * σ j t a) = _
  simp only [Fintype.sum_sum_type, lambda, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  · have he (o : D.Original) :
        (if D.consistent x.val o then (1 - D.b) / ((D.N : ℝ) * D.J) else 0) * σ j (D.orig j o) a =
          if D.consistent x.val o then (1 - D.b) / ((D.N : ℝ) * D.J) * σ j (D.orig j o) a else 0 := by
      split_ifs <;> simp
    change (∑ o, (if D.consistent x.val o then _ else 0) * σ j (D.orig j o) a) = _
    simp_rw [he, D.sum_consistent, ← Finset.mul_sum]
    unfold averageAction
    ring
  · have he (z : A j) :
        σ j (D.commit j z) a = if z = a then 1 else 0 := by
      by_cases hza : z = a
      · subst a; simpa using D.commitment_of_bne h σ hσ j z
      · have hz := D.commitment_of_bne h σ hσ j z
        have hsum := two_coordinates_le_one (show IsProbability (σ j (D.commit j z)).mass from
          ⟨(σ j (D.commit j z)).nonneg, (σ j (D.commit j z)).finite_total⟩) hza
        rw [if_neg hza]
        linarith [(σ j (D.commit j z)).nonneg a]
    change (∑ z, D.b * biasMass D.b D.nu x.val j z * σ j (D.commit j z) a) = _
    simp_rw [he, mul_ite, mul_one, mul_zero]
    simp

private theorem state_factor (σ : D.Strategy) (x : D.Small) (i : I) (o : D.Original) (ai : A i)
    (c : Opp A i) :
    (∑ t : D.Profile, if t i = D.orig i o then
      (∏ j, D.lambda x j (t j)) * D.payoff i (Geometry.insert i ai c) t *
        ∏ j : {j : I // j ≠ i}, σ j.val (t j.val) (c j) else 0) =
      D.g i (Geometry.insert i ai c) * D.lambda x i (D.orig i o) *
        ∏ j : {j : I // j ≠ i}, ∑ tj : D.Ty j.val, D.lambda x j.val tj * σ j.val tj (c j) := by
  letI : ∀ i, Fintype (D.Ty i) := fun _ => inferInstance
  let p := Geometry.insert i ai c
  let L := fun (j : {j : I // j ≠ i}) (z : D.Ty j.val) => D.lambda x j.val z * σ j.val z (c j)
  let f := fun u => D.g i p * D.lambda x i u
  calc
    _ = ∑ t : D.Profile, if t i = D.orig i o then f (t i) * ∏ j, L j (t j.val) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      split_ifs with ht
      · have hpay : D.payoff i p t = D.g i p := by simp [payoff, ht, orig]
        rw [hpay, Fintype.prod_eq_mul_prod_subtype_ne (fun j => D.lambda x j (t j)) i]
        simp only [L, f, Finset.prod_mul_distrib]
        ring
      · rfl
    _ = _ := by
      convert sum_fixed_product i (D.orig i o) f L using 1
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t i = D.orig i o <;> simp [ht]

theorem smallContributionStatement_proved : D.SmallContributionStatement := by
  intro h σ hσ i o ai
  unfold numerator pi1
  let ap := fun (t : D.Profile) (c : Opp A i) => D.payoff i (Geometry.insert i ai c) t *
    ∏ j : {j : I // j ≠ i}, σ j.val (t j.val) (c j)
  have he (t : D.Profile) :
      (if t i = D.orig i o then (∑ x : D.Small, D.fullMass / (1-D.b) * ∏ j, D.lambda x j (t j)) *
          (∑ c, ap t c) else 0) =
      ∑ x : D.Small, ∑ c : Opp A i, D.fullMass / (1-D.b) *
        (if t i = D.orig i o then (∏ j, D.lambda x j (t j)) * ap t c else 0) := by
    split_ifs <;> simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  change (∑ t, if t i = D.orig i o then _ * (∑ c, ap t c) else 0) = _
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hc (c : Opp A i) : (∑ t : D.Profile, if t i = D.orig i o then
      (∏ j, D.lambda x j (t j)) * ap t c else 0) =
      D.g i (Geometry.insert i ai c) * D.lambda x i (D.orig i o) *
      ∏ j : {j : I // j ≠ i}, phi D.b (D.X σ x.val) j.val (c j) := by
    simpa only [ap, ← mul_assoc, D.lambda_action h σ hσ] using D.state_factor σ x i o ai c
  simp_rw [hc]
  simp only [orig, lambda]
  split_ifs with hconsistent
  · change _ = _ * (∑ c : Opp A i, (∏ j, phi D.b (D.X σ x.val) j.val (c j)) *
      D.g i (Geometry.insert i ai c))
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    have hden : 1 - D.b ≠ 0 := by linarith [D.b_lt_half]
    field_simp [hden]
  · simp

end KM.V3.Prior.Data
