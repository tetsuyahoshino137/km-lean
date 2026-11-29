import KM.V3.OutcomeSplit
import KM.V3.NoiseExperiment
import KM.V3.PriorNumerator
import KM.V3.ComparisonComponent
import KM.V3.SmallNoise

noncomputable section
open scoped BigOperators
open Classical
namespace KM.V3.Prior.Data
open Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem totalMass_formula (ht : D.TotalMassStatement) :
    D.totalMass = D.ProbSmall / (1-D.b) + Fintype.card I * D.ProbLarge + D.delta +
      Fintype.card I * D.b / 2 := by
  simp only [totalMass, pi, Finset.sum_add_distrib, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]

theorem totalMass_ge_one (ht : D.TotalMassStatement) : 1 ≤ D.totalMass := by
  obtain ⟨o⟩ := D.original_nonempty
  have hd := (D.delta_bound o).1
  have hB : 0 ≤ D.ProbSmall := Finset.sum_nonneg fun _ _ => D.fullMass_pos.le
  have hL : 0 ≤ D.ProbLarge := Finset.sum_nonneg fun _ _ => D.fullMass_pos.le
  have hδ : 0 < 1-D.b := by linarith [D.b_lt_half]
  have hb : D.ProbSmall ≤ D.ProbSmall / (1-D.b) :=
    (le_div_iff₀ hδ).2 (by nlinarith [mul_nonneg hB D.b_pos.le])
  have hn : 2 ≤ (Fintype.card I : ℝ) := by exact_mod_cast D.hI
  rw [D.totalMass_formula ht]
  nlinarith [D.small_add_large, mul_nonneg (by linarith : 0 ≤ (Fintype.card I : ℝ) - 1) hL,
    mul_nonneg (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ Fintype.card I) D.b_pos.le]

theorem eventMass_original (h : D.Valid) :
    (D.elaboration h).prior.eventMass D.originalEvent =
      (1-D.b)^(Fintype.card I-1) * D.ProbSmall / D.totalMass := by
  let w (i : I) (_ : D.Ty i) := (1 : ℝ)
  have hmean (x : D.Full) (i : I) : D.meanOriginal w x i = 1 := by
    simp [meanOriginal, w, D.N_pos.ne', D.J_pos.ne']
  have ho := D.sum_original_weighted w
  simp only [hmean, Finset.prod_const_one, mul_one] at ho
  simp only [w, Finset.prod_const_one, mul_one] at ho
  have ho' : (∑ t, if t ∈ D.originalEvent then D.pi t else 0) =
      (1-D.b)^(Fintype.card I-1) * D.ProbSmall := by
    simpa only [hmean, Finset.prod_const_one, mul_one, ProbSmall] using ho
  change (∑' t : D.Profile, if t ∈ D.originalEvent then D.priorMass t else 0) = _
  rw [tsum_fintype, ← ho', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t ∈ D.originalEvent <;> simp [ht, priorMass]

theorem delta_le_b : D.delta ≤ D.b := by
  obtain ⟨o⟩ := D.original_nonempty
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.N_pos
  have hJ : (1 : ℝ) ≤ D.J := by exact_mod_cast D.J_pos
  have hr : D.refMarginal o ≤ 1 := by
    unfold refMarginal
    have hh := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hJ)
      (one_le_pow₀ hJ (n := Fintype.card (Coord A) * o.1.val))
    exact (div_le_one (zero_lt_one.trans_le hh)).2 hh
  calc
    _ ≤ D.b / D.J * D.refMarginal o := (D.delta_bound o).2
    _ ≤ D.b / D.J := mul_le_of_le_one_right (div_nonneg D.b_pos.le (Nat.cast_nonneg _)) hr
    _ ≤ D.b := div_le_self D.b_pos.le hJ

theorem normal_of_mass (ht : D.TotalMassStatement) (hlarge : D.ProbLarge ≤ D.b^2) :
    D.NormalStatement := by
  intro h
  refine ⟨?_, ?_, by linarith [D.b_pos, mul_nonneg (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _) D.b_pos.le]⟩
  · intro i o t hi _ a
    change D.payoff i a t = D.g i a
    simp [payoff, hi, orig]
  · let n := (Fintype.card I : ℝ)
    let P := (1 - D.b) ^ (Fintype.card I - 1)
    have hn : 2 ≤ n := by dsimp [n]; exact_mod_cast D.hI
    have hn' : (1 : ℕ) ≤ Fintype.card I := by have := D.hI; omega
    have hx := D.small_add_large
    have hs : 0 ≤ D.ProbSmall := Finset.sum_nonneg fun _ _ => D.fullMass_pos.le
    have hl : 0 ≤ D.ProbLarge := Finset.sum_nonneg fun _ _ => D.fullMass_pos.le
    have hs1 : D.ProbSmall ≤ 1 := by linarith
    have hT := D.totalMass_ge_one ht
    have hP : 1 -(n-1)*D.b ≤ P := by
      dsimp [P,n]
      simpa [Nat.cast_sub hn', sub_eq_add_neg] using
        (one_add_mul_le_pow (a := -D.b) (by linarith [D.b_lt_half]) (Fintype.card I-1))
    have hP' : D.ProbSmall - (n-1)*D.b ≤ D.ProbSmall * P := by
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hP), mul_nonneg
        (mul_nonneg (by linarith : 0 ≤ n-1) D.b_pos.le) (sub_nonneg.mpr hs1)]
    have hd : 0 < 1 - D.b := by linarith [D.b_lt_half]
    have hquot : D.ProbSmall / (1 - D.b) ≤ D.ProbSmall + 2*D.b := by
      apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg D.b_pos.le (sub_nonneg.mpr hs1),
        mul_nonneg D.b_pos.le (by linarith [D.b_lt_half] : 0 ≤ 1 - 2*D.b)]
    have hnl : n * D.ProbLarge ≤ n * D.b / 2 := by
      have hhalf : D.ProbLarge ≤ D.b / 2 := by
        nlinarith [mul_nonneg D.b_pos.le (by linarith [D.b_lt_half] : 0 ≤ 1/2-D.b)]
      nlinarith [mul_le_mul_of_nonneg_left hhalf (by linarith : 0 ≤ n)]
    have hsum : D.totalMass - P*D.ProbSmall ≤ (2*n+2)*D.b := by
      rw [D.totalMass_formula ht]
      change D.ProbSmall / _ + n * _ + _ + n * _ / 2 - _ ≤ _
      nlinarith [D.delta_le_b]
    have hev := (D.elaboration h).prior.eventMass_le_one D.originalEvent
    rw [D.eventMass_original h] at hev ⊢
    change 1 - P * D.ProbSmall / D.totalMass ≤ _
    have hnum : 0 ≤ D.totalMass - P * D.ProbSmall := by
      have := (div_le_iff₀ (by linarith : 0 < D.totalMass)).mp hev
      dsimp [P]; linarith
    calc
      _ = (D.totalMass - P * D.ProbSmall) / D.totalMass := by
        field_simp [D.totalMass_ne_zero_of_valid h]
      _ ≤ _ := (div_le_self hnum hT).trans hsum

end KM.V3.Prior.Data
