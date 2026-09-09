import KM.ProbeNetworkConstruction

/-! The complete network still evaluates exactly after adding concrete probe
incentives. No BNE of the unmodified baseline game is assumed. -/
noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeGateIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeGatePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)

def nodeType (n : Fin M) :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Types C :=
  ManyGateNetwork.outputType R C hRC (recipientType p hO R recipient) last n

def inputVector
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (s : ManyGateNetwork.Source (InputTypes O A R Q) R) (b : A s.1) : ℝ :=
  σ s.1 (ManyGateNetwork.originalType (ProbeSeed.prior p R ρ hρ)
    (ProbeSeed.positive_marginals p hO R C hRC ρ hρ) R C (recipientType p hO R recipient) last s.1 s.2) b

theorem every_bne_evaluates (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (hσ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).IsBNE σ) :
    (fun n => σ C (nodeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv n) Chigh) =
      N.eval (inputVector p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ) := by
  apply N.eq_eval_of_gate_equations
  intro n
  exact ManyGateNetwork.replacement_every_bne_gate (ProbeSeed.prior p R ρ hρ)
    (ProbeSeed.positive_marginals p hO R C hRC ρ hρ) R C hRC (recipientType p hO R recipient) last
    g N Rhigh Rlow Chigh Clow fillerAction
    (ρ/ProbeSeed.normalizer O A R Q ρ) (varpi/ProbeSeed.normalizer O A R Q ρ)
    (div_pos hρ (ProbeSeed.normalizer_pos hρ)) (div_pos hv (ProbeSeed.normalizer_pos hρ))
    (payoff p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv)
    (fun t n ht a => payoff_keeps_node p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R n t ht a)
    (fun t n ht a => payoff_keeps_node p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv C n t ht a)
    hR hC σ hσ n

#print axioms every_bne_evaluates
end KM.ProbeNetwork
