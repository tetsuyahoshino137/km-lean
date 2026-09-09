import KM.ProbeSeed
import KM.ManyGatePayoffReplacement

/-! Threshold probe types and the complete finite network share one actual
elaboration. Only probe and seed-auxiliary payoffs are replaced; fresh network
helpers retain their entire payoff tables. -/
noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeNetworkIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeNetworkPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev InputTypes (O A : I → Type) (R : I) (Q : ℕ) : I → Type :=
  fun i => ProbeSeed.Types (O := O) (A := A) R Q i

def recipientType (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
    (R : I) {Q : ℕ} (recipient : O R) : InputTypes O A R Q R :=
  ProbeSeed.originalType p hO R R recipient

variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)

def baseline : Elaboration I A := ManyGateNetwork.game
  (ProbeSeed.prior p R ρ hρ) (ProbeSeed.positive_marginals p hO R C hRC ρ hρ)
  R C (recipientType p hO R recipient) last g N Rhigh Rlow Chigh Clow fillerAction
  (ρ/ProbeSeed.normalizer O A R Q ρ) (varpi/ProbeSeed.normalizer O A R Q ρ)
  (div_pos hρ (ProbeSeed.normalizer_pos hρ)) (div_pos hv (ProbeSeed.normalizer_pos hρ))

instance baseline_types_fintype (i : I) :
    Fintype ((baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Types i) :=
  inferInstanceAs (Fintype (ManyGateNetwork.Types R C (recipientType p hO R recipient) last i))

def originalType (i : I) (t : O i) :
    (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Types i :=
  ManyGateNetwork.originalType (ProbeSeed.prior p R ρ hρ)
    (ProbeSeed.positive_marginals p hO R C hRC ρ hρ) R C (recipientType p hO R recipient) last i
    (ProbeSeed.originalType p hO R i t)

def probeType (k : ProbeSeed.Key O A R Q) :
    (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Types C :=
  ManyGateNetwork.originalType (ProbeSeed.prior p R ρ hρ)
    (ProbeSeed.positive_marginals p hO R C hRC ρ hρ) R C (recipientType p hO R recipient) last C
    (ProbeSeed.auxiliaryType R C (Ne.symm hRC) k)

def threshold (k : ProbeSeed.Key O A R Q) : ℝ := ((k.2.2.val : ℝ)+1/2)/Q

def payoff (i : I) (a : ActionProfile I A)
    (t : (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State) : ℝ :=
  match (t i).val with
  | .inl s =>
      match s.val with
      | .inl _ => (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).payoff i a t
      | .inr k =>
          if i = C then
            if (t R).val = .inl (ProbeSeed.originalType p hO R R k.1) then
              GateExtension.helperPayoff Chigh Clow
                (((if a R = k.2.1 then 1 else 0)-threshold R k)/ρ) (a C)
            else 0
          else if a i = fillerAction i then 1 else 0
  | .inr _ => (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).payoff i a t

def game : Elaboration I A :=
  (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).replacePayoff
    (payoff p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv)

theorem game_finite :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).IsFinite :=
  Elaboration.replacePayoff_finite _ _

theorem game_bne_exists :
    ∃ σ, (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).IsBNE σ := by
  letI : ∀ i, Nonempty (A i) := fun i => ⟨fillerAction i⟩
  exact Elaboration.replacePayoff_bne_exists _ _

theorem payoff_keeps_node (i : I) (n : Fin M)
    (t : (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State)
    (ht : (t i).val = .inr (.inl n)) (a : ActionProfile I A) :
    payoff p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv i a t =
      (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).payoff i a t := by
  simp only [payoff, ht]

theorem payoff_keeps_original (i : I) (v : O i)
    (t : (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State)
    (ht : t i = originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv i v)
    (a : ActionProfile I A) :
    payoff p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv i a t =
      (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).payoff i a t := by
  simp only [payoff, ht, originalType, ManyGateNetwork.originalType, ProbeSeed.originalType]

theorem original_normal (i : I) (t : O i) :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).IsNormal g i
      (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv i t) := by
  apply Elaboration.replacePayoff_normal
  · exact ManyGateNetwork.original_normal (ProbeSeed.prior p R ρ hρ)
      (ProbeSeed.positive_marginals p hO R C hRC ρ hρ) R C hRC (recipientType p hO R recipient) last
      g N Rhigh Rlow Chigh Clow fillerAction _ _ _ _ i (ProbeSeed.originalType p hO R i t)
  · exact payoff_keeps_original p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv i t

end KM.ProbeNetwork
