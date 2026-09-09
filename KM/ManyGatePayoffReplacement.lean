import KM.ManyGateEvaluation
import KM.PayoffReplacement

/-! Every equilibrium of the constructed network evaluates every gate. -/
noncomputable section
namespace KM.ManyGateNetwork
open scoped BigOperators
local instance manyReplacementPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type} [Fintype I] {O A : I → Type} {M : ℕ}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance manyReplacementIndexDecidableEq : DecidableEq I := Classical.decEq I

variable (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) (last : Fin M)
  (g : BaseGame I A) (N : Specification O A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

local instance manyReplacementTypesFintype (i : I) : Fintype ((game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Types i) :=
  inferInstanceAs (Fintype (Types R C recipient last i))

variable (u : I → ActionProfile I A → (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).State → ℝ)
  (hRkeep : ∀ t n, (t R).val = .inr (.inl n) → ∀ a, u R a t = (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).payoff R a t)
  (hCkeep : ∀ t n, (t C).val = .inr (.inl n) → ∀ a, u C a t = (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).payoff C a t)

include hRkeep in
theorem replacement_controller_numerator (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy) (n : Fin M) (a : A R) :
    ((game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).replacePayoff u).expectedPayoffNumerator σ R (controllerType R C recipient last n) a =
      if a = Rhigh then
        (N.affineInput (fun s b => σ s.1 (originalType p hO R C recipient last s.1 s.2) b)
          (fun j => σ C (outputType R C hRC recipient last j) Chigh) n
          - σ C (outputType R C hRC recipient last n) Chigh) / totalWeight O R M r varpi
      else if a = Rlow then 0 else -((Fintype.card (Source O R) : ℝ)+(M : ℝ))*r / totalWeight O R M r varpi := by
  rw [Elaboration.replacePayoff_numerator_eq]
  · exact controller_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n a
  · intro t ht b
    exact hRkeep t n (congrArg Subtype.val ht) b

include hCkeep in
theorem replacement_output_numerator (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy) (n : Fin M) (a : A C) :
    ((game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).replacePayoff u).expectedPayoffNumerator σ C (outputType R C hRC recipient last n) a =
      if a = Chigh then (σ R (controllerType R C recipient last n) Rhigh-1/2)/totalWeight O R M r varpi
      else if a = Clow then 0 else -r/totalWeight O R M r varpi := by
  rw [Elaboration.replacePayoff_numerator_eq]
  · exact output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n a
  · intro t ht b
    exact hCkeep t n (congrArg Subtype.val ht) b

include hRkeep hCkeep in
/-- This is the exact clipped affine equation at every node, calculated from
all states of the actual elaboration, uniformly over all Bayesian equilibria. -/
theorem replacement_every_bne_gate (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (hσ : ((game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).replacePayoff u).IsBNE σ)
    (n : Fin M) :
    σ C (outputType R C hRC recipient last n) Chigh =
      clip01 (N.affineInput (fun s b => σ s.1 (originalType p hO R C recipient last s.1 s.2) b) (fun j => σ C (outputType R C hRC recipient last j) Chigh) n) := by
  have hW : 0 < totalWeight O R M r varpi := totalWeight_pos hr hv
  have hM : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt last.isLt)
  have hcount : 0 < (Fintype.card (Source O R) : ℝ)+(M : ℝ) := by positivity
  refine ((game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).replacePayoff u).bne_gate_output_eq_clip
    hσ R C (controllerType R C recipient last n) (outputType R C hRC recipient last n) Rhigh Rlow Chigh Clow hR hC ?_ ?_
    (N.affineInput (fun s b => σ s.1 (originalType p hO R C recipient last s.1 s.2) b) (fun j => σ C (outputType R C hRC recipient last j) Chigh) n)
    (1/totalWeight O R M r varpi) (1/totalWeight O R M r varpi)
    (one_div_pos.mpr hW) (one_div_pos.mpr hW) ?_ ?_
  · intro a hah hal
    rw [replacement_controller_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv u hRkeep σ n a,
      replacement_controller_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv u hRkeep σ n Rlow]
    simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hR), ↓reduceIte]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hcount) hr) hW
  · intro a hah hal
    rw [replacement_output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv u hCkeep σ n a,
      replacement_output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv u hCkeep σ n Clow]
    simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hC), ↓reduceIte]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hr) hW
  · rw [replacement_controller_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv u hRkeep σ n Rhigh,
      replacement_controller_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv u hRkeep σ n Rlow]
    simp only [if_neg (Ne.symm hR), ↓reduceIte, sub_zero]
    ring
  · rw [replacement_output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv u hCkeep σ n Chigh,
      replacement_output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv u hCkeep σ n Clow]
    simp only [if_neg (Ne.symm hC), ↓reduceIte, sub_zero]
    ring

#print axioms replacement_every_bne_gate
end KM.ManyGateNetwork
