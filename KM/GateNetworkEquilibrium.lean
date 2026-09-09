import KM.GateNetworkIncentives

/-! Every equilibrium of the constructed network evaluates every gate. -/
noncomputable section
namespace KM.GateNetwork
open scoped BigOperators
local instance networkEquilibriumPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance networkEquilibriumBoolDecidableEq : DecidableEq Bool := Classical.decEq Bool
variable {S T A B : Type} {M : ℕ}
  [Fintype S] [Fintype T] [Fintype A] [Fintype B]

private theorem sum_pair_values (N : Specification T B M) (z : Fin M → ℝ) (n : Fin M) :
    (∑ j, if n = j then N.bias n-z j else N.wire n j*z j) =
      N.bias n-z n + ∑ j, N.wire n j*z j := by
  classical
  have hterm (j : Fin M) :
      (if n = j then N.bias n-z j else N.wire n j*z j) =
        (if n = j then N.bias n-z n else 0) + N.wire n j*z j := by
    by_cases h : n = j
    · subst j; simp
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

variable (p : DiscreteProb (S × T)) (recipient : S) (last : Fin M)
  (hS : ∀ s, ∃ t, 0 < p (s,t)) (hT : ∀ t, ∃ s, 0 < p (s,t))
  (g : BaseGame Bool (Actions A B)) (N : Specification T B M)
  (Rhigh Rlow : A) (Chigh Clow : B) (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

theorem controller_numerator (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy)
    (n : Fin M) (a : A) :
    (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).expectedPayoffNumerator σ false (.inr n) a =
      if a = Rhigh then
        (N.affineInput (fun t b => σ true (.inl t) b) (fun j => σ true (.inr j) Chigh) n
          - σ true (.inr n) Chigh) / totalWeight T M r varpi
      else if a = Rlow then 0
      else -((Fintype.card T : ℝ)+(M : ℝ))*r / totalWeight T M r varpi := by
  classical
  rw [controller_numerator_atoms p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv]
  simp_rw [expectation_read p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv,
    expectation_controller_pair p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv]
  by_cases hh : a = Rhigh
  · simp only [if_pos hh]
    have hscale (v : ℝ) : (r/totalWeight T M r varpi)*(v/r) = v/totalWeight T M r varpi := by
      field_simp [ne_of_gt hr]
    simp_rw [hscale, ← Finset.sum_div]
    rw [sum_pair_values]
    unfold Specification.affineInput
    ring
  · by_cases hl : a = Rlow
    · simp only [if_neg hh, if_pos hl, mul_zero, Finset.sum_const_zero, add_zero]
    · simp only [if_neg hh, if_neg hl, mul_neg_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem output_numerator (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy)
    (n : Fin M) (a : B) :
    (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).expectedPayoffNumerator σ true (.inr n) a =
      if a = Chigh then (σ false (.inr n) Rhigh-1/2)/totalWeight T M r varpi
      else if a = Clow then 0 else -r/totalWeight T M r varpi := by
  classical
  rw [output_numerator_atoms p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv]
  simp_rw [expectation_output_pair p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hh : a = Chigh
  · simp only [if_pos hh]
    field_simp [ne_of_gt hr]
  · by_cases hl : a = Clow
    · simp only [if_neg hh, if_pos hl, mul_zero, Finset.sum_const_zero, add_zero]
    · simp [hh, hl, neg_div]

/-- This is the exact clipped affine equation at every node, calculated from
all states of the actual elaboration, uniformly over all Bayesian equilibria. -/
theorem every_bne_gate (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy)
    (hσ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).IsBNE σ)
    (n : Fin M) :
    σ true (.inr n) Chigh =
      clip01 (N.affineInput (fun t b => σ true (.inl t) b) (fun j => σ true (.inr j) Chigh) n) := by
  have hW : 0 < totalWeight T M r varpi := totalWeight_pos hr hv
  have hM : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt last.isLt)
  have hcount : 0 < (Fintype.card T : ℝ)+(M : ℝ) := by positivity
  refine (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).bne_gate_output_eq_clip
    hσ false true (.inr n) (.inr n) Rhigh Rlow Chigh Clow hR hC ?_ ?_
    (N.affineInput (fun t b => σ true (.inl t) b) (fun j => σ true (.inr j) Chigh) n)
    (1/totalWeight T M r varpi) (1/totalWeight T M r varpi)
    (one_div_pos.mpr hW) (one_div_pos.mpr hW) ?_ ?_
  · intro a hah hal
    rw [controller_numerator p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ n a,
      controller_numerator p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ n Rlow]
    simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hR), ↓reduceIte]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hcount) hr) hW
  · intro a hah hal
    rw [output_numerator p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ n a,
      output_numerator p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ n Clow]
    simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hC), ↓reduceIte]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hr) hW
  · rw [controller_numerator p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ n Rhigh,
      controller_numerator p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ n Rlow]
    simp only [if_neg (Ne.symm hR), ↓reduceIte, sub_zero]
    ring
  · rw [output_numerator p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ n Chigh,
      output_numerator p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ n Clow]
    simp only [if_neg (Ne.symm hC), ↓reduceIte, sub_zero]
    ring

#print axioms every_bne_gate
end KM.GateNetwork
