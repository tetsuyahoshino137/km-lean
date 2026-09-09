import KM.ManyGateNumerators

/-! Every equilibrium of the constructed network evaluates every gate. -/
noncomputable section
namespace KM.ManyGateNetwork
open scoped BigOperators
local instance networkEquilibriumPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type} [Fintype I] {O A : I → Type} {M : ℕ}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance manyEquilibriumIndexDecidableEq : DecidableEq I := Classical.decEq I

private theorem sum_pair_values {R : I} (N : Specification O A R M) (z : Fin M → ℝ) (n : Fin M) :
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

variable (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) (last : Fin M)
  (g : BaseGame I A) (N : Specification O A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

theorem controller_numerator (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (n : Fin M) (a : A R) :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).expectedPayoffNumerator σ R (controllerType R C recipient last n) a =
      if a = Rhigh then
        (N.affineInput (fun s b => σ s.1 (originalType p hO R C recipient last s.1 s.2) b) (fun j => σ C (outputType R C hRC recipient last j) Chigh) n
          - σ C (outputType R C hRC recipient last n) Chigh) / totalWeight O R M r varpi
      else if a = Rlow then 0
      else -((Fintype.card (Source O R) : ℝ)+(M : ℝ))*r / totalWeight O R M r varpi := by
  classical
  rw [controller_numerator_atoms p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv]
  simp_rw [expectation_read p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv,
    expectation_controller_pair p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv]
  by_cases hh : a = Rhigh
  · simp only [if_pos hh]
    have hscale (v : ℝ) : (r/totalWeight O R M r varpi)*(v/r) = v/totalWeight O R M r varpi := by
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

include hRC in
theorem output_numerator (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (n : Fin M) (a : A C) :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).expectedPayoffNumerator σ C (outputType R C hRC recipient last n) a =
      if a = Chigh then (σ R (controllerType R C recipient last n) Rhigh-1/2)/totalWeight O R M r varpi
      else if a = Clow then 0 else -r/totalWeight O R M r varpi := by
  classical
  rw [output_numerator_atoms p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv]
  simp_rw [expectation_output_pair p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv]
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
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (hσ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).IsBNE σ)
    (n : Fin M) :
    σ C (outputType R C hRC recipient last n) Chigh =
      clip01 (N.affineInput (fun s b => σ s.1 (originalType p hO R C recipient last s.1 s.2) b) (fun j => σ C (outputType R C hRC recipient last j) Chigh) n) := by
  have hW : 0 < totalWeight O R M r varpi := totalWeight_pos hr hv
  have hM : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt last.isLt)
  have hcount : 0 < (Fintype.card (Source O R) : ℝ)+(M : ℝ) := by positivity
  refine (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).bne_gate_output_eq_clip
    hσ R C (controllerType R C recipient last n) (outputType R C hRC recipient last n) Rhigh Rlow Chigh Clow hR hC ?_ ?_
    (N.affineInput (fun s b => σ s.1 (originalType p hO R C recipient last s.1 s.2) b) (fun j => σ C (outputType R C hRC recipient last j) Chigh) n)
    (1/totalWeight O R M r varpi) (1/totalWeight O R M r varpi)
    (one_div_pos.mpr hW) (one_div_pos.mpr hW) ?_ ?_
  · intro a hah hal
    rw [controller_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n a,
      controller_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n Rlow]
    simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hR), ↓reduceIte]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hcount) hr) hW
  · intro a hah hal
    rw [output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n a,
      output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n Clow]
    simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hC), ↓reduceIte]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hr) hW
  · rw [controller_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n Rhigh,
      controller_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n Rlow]
    simp only [if_neg (Ne.symm hR), ↓reduceIte, sub_zero]
    ring
  · rw [output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n Chigh,
      output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n Clow]
    simp only [if_neg (Ne.symm hC), ↓reduceIte, sub_zero]
    ring

#print axioms every_bne_gate
end KM.ManyGateNetwork
