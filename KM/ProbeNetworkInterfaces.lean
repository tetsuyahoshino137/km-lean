import KM.ProbeNetworkRealization

noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeInterfaceIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeInterfacePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)


/-- A flat enumeration of all original, probe, read, internal and output states. -/
def observation : ProbeSeed.Atom O A R Q ⊕
    ManyGateNetwork.Extra (InputTypes O A R Q) R M →
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State
  | .inl ω => seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv ω
  | .inr e => networkState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv e

/-- No original, probe or network atom collides after observing all players' types. -/
theorem observation_injective : Function.Injective (observation p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv) := by
  have hnet := TrimmedFiniteStateBuilder.observation_injective _
    (ManyGateNetwork.rawObserve_injective R C hRC (recipientType (A := A) (Q := Q) p hO R recipient) last)
  have hseed := TrimmedFiniteStateBuilder.observation_injective _
    (ProbeSeed.rawObserve_injective (O := O) (A := A) R C hRC (Q := Q))
  intro ω η he
  cases ω with
  | inl ω =>
      cases η with
      | inl η =>
          have hh := Sum.inl.inj (hnet he)
          exact congrArg Sum.inl (hseed hh)
      | inr η => exact (Sum.noConfusion (hnet he))
  | inr ω =>
      cases η with
      | inl η => exact (Sum.noConfusion (hnet he))
      | inr η => exact congrArg Sum.inr (Sum.inr.inj (hnet he))

#print axioms observation_injective
#print axioms exists_small_network
end KM.ProbeNetwork
