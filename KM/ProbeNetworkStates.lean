import KM.ProbeNetworkGates
import KM.FiniteStatePayoffReplacement

/-! Supported-state identities for the probe incentives in the combined game. -/
noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeStateIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeStatePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)

def baseState (v : ∀ i, InputTypes O A R Q i) :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State :=
  ManyGateNetwork.observation R C (recipientType p hO R recipient) last (.inl v)

def seedState (ω : ProbeSeed.Atom O A R Q) :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State :=
  baseState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv
    (ProbeSeed.observation R ω)

def networkState (ω : ManyGateNetwork.Extra (InputTypes O A R Q) R M) :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State :=
  ManyGateNetwork.observation R C (recipientType p hO R recipient) last (.inr ω)

@[simp] theorem seed_original (v : ∀ i, O i) (i : I) :
    seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (.inl v) i =
      originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv i (v i) := by
  apply Subtype.ext
  exact congrArg Sum.inl (ProbeSeed.observation_original p hO R v i)

@[simp] theorem seed_probe_owner (k : ProbeSeed.Key O A R Q) :
    seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (.inr k) R =
      originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R k.1 := by
  apply Subtype.ext
  exact congrArg Sum.inl (ProbeSeed.observation_probe_owner p hO R k)

@[simp] theorem seed_probe_type (k : ProbeSeed.Key O A R Q) :
    seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (.inr k) C =
      probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv k := by
  apply Subtype.ext
  exact congrArg Sum.inl (ProbeSeed.observation_probe_aux R k C (Ne.symm hRC))

theorem probeType_injective : Function.Injective
    (probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv) := by
  intro k l h
  have hs := Sum.inl.inj (congrArg Subtype.val h)
  exact Sum.inr.inj (congrArg Subtype.val hs)

theorem payoff_probe_when_read (k : ProbeSeed.Key O A R Q) (n : Fin M)
    (t : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State)
    (hc : t C = probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv k)
    (hn : (t R).val = .inr (.inl n)) (a : ActionProfile I A) :
    payoff p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv C a t = 0 := by
  simp only [payoff, hc, probeType, ManyGateNetwork.originalType, ProbeSeed.auxiliaryType,
    ↓reduceIte, hn, Sum.inr_ne_inl]

theorem payoff_probe_active (k : ProbeSeed.Key O A R Q) (a : ActionProfile I A) :
    payoff p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv C a
      (seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (.inr k)) =
      GateExtension.helperPayoff Chigh Clow (((if a R = k.2.1 then 1 else 0)-threshold R k)/ρ) (a C) := by
  simp only [payoff, seed_probe_type, probeType, ManyGateNetwork.originalType,
    ProbeSeed.auxiliaryType, ↓reduceIte, seed_probe_owner, originalType]

def probeIntegrand
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (k : ProbeSeed.Key O A R Q) (a : A C)
    (t : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State) : ℝ :=
  if t C = probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv k then
    ∑ v : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).OpponentAction C,
      (∏ j : {j : I // j ≠ C}, σ j (t j) (v j)) *
        payoff p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv C
          ((game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).insertAction C a v) t
  else 0

theorem probeIntegrand_network_zero
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (k : ProbeSeed.Key O A R Q) (a : A C)
    (e : ManyGateNetwork.Extra (InputTypes O A R Q) R M) :
    probeIntegrand p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ k a
      (networkState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv e) = 0 := by
  unfold probeIntegrand
  split_ifs with hc
  · rcases e with ⟨n,s⟩ | (⟨n,j⟩ | ⟨⟩)
    · have hn : (networkState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (.inl (n,s)) R).val = .inr (.inl n) :=
        ManyGateNetwork.read_at_controller R C (recipientType p hO R recipient) last n s
      apply Finset.sum_eq_zero
      intro v _
      rw [payoff_probe_when_read p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv k n _ hc hn, mul_zero]
    · have hv := congrArg Subtype.val hc
      simp [networkState, ManyGateNetwork.observation, TrimmedFiniteStateBuilder.observation,
        ManyGateNetwork.rawObserve, ManyGateNetwork.extraObserve, Ne.symm hRC,
        probeType, ManyGateNetwork.originalType] at hv
    · have hv := congrArg Subtype.val hc
      simp [networkState, ManyGateNetwork.observation, TrimmedFiniteStateBuilder.observation,
        ManyGateNetwork.rawObserve, ManyGateNetwork.extraObserve, Ne.symm hRC,
        probeType, ManyGateNetwork.originalType] at hv
  · rfl

theorem probeIntegrand_original_zero
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (k : ProbeSeed.Key O A R Q) (a : A C) (v : ∀ i, O i) :
    probeIntegrand p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ k a
      (seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (.inl v)) = 0 := by
  unfold probeIntegrand
  rw [if_neg]
  intro h
  have hs := Sum.inl.inj (congrArg Subtype.val h)
  have hr := congrArg Subtype.val hs
  simp [seedState, baseState, ManyGateNetwork.observation, TrimmedFiniteStateBuilder.observation,
    ManyGateNetwork.rawObserve, ProbeSeed.observation, ProbeSeed.rawObserve,
    probeType, ManyGateNetwork.originalType, ProbeSeed.auxiliaryType] at hr

end KM.ProbeNetwork
