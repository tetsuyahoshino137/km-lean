import KM.ProbeInputWeights

noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeReadVectorIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeReadVectorPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)


def originalVector (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy) : Coordinate O A R → ℝ
  | .inl (t,b) => σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R t) b
  | .inr ⟨s,b⟩ => σ s.1 (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv s.1 s.2) b

def readVector (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy) : Coordinate O A R → ℝ :=
  Circuit.inputTransform (readWeights p hO R C hRC Chigh Q) (inputVector p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ)

theorem readVector_own (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy) (t : O R) (b : A R) :
    readVector p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ (.inl (t,b)) =
      (∑ n : Fin Q, σ C (probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (t,b,n)) Chigh)/Q := by
  unfold readVector
  rw [inputTransform_own]
  rfl

theorem readVector_direct (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (s : ManyGateNetwork.Source O R) (b : A s.1) :
    readVector p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ (.inr ⟨s,b⟩) = σ s.1 (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv s.1 s.2) b := by
  unfold readVector
  rw [inputTransform_direct]
  rfl

/-- Every original coordinate is read uniformly at every equilibrium of the
same game, including the recipient's own strategy. -/
theorem every_bne_read_error (hC : Chigh ≠ Clow) (hQ : 0 < Q)
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy) (hσ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).IsBNE σ) :
    ‖readVector p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ-originalVector p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ‖ ≤ 1/(Q : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 1/(Q : ℝ))).mpr
  intro c
  cases c with
  | inl k =>
      obtain ⟨t,b⟩ := k
      simpa only [Pi.sub_apply, Real.norm_eq_abs, readVector_own, originalVector] using
        every_bne_probe_average p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv hC hQ σ hσ t b
  | inr k =>
      obtain ⟨s,b⟩ := k
      simp only [Pi.sub_apply, readVector_direct, originalVector, sub_self, norm_zero]
      positivity

#print axioms every_bne_read_error
end KM.ProbeNetwork
