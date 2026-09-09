import KM.ProbeNetworkProbeExpectations

/-! Exact integration through both finite normalizations of the combined
probe/network construction. Original raw weights are never changed. -/
noncomputable section
open scoped BigOperators
namespace KM.ManyGateNetwork
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance manyIntegralIndexDecidableEq : DecidableEq I := Classical.decEq I
variable (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
  (R C : I) (recipient : O R) {M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : Specification O A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)
local instance integralTypesFintype (i : I) :
    Fintype ((game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Types i) :=
  inferInstanceAs (Fintype (Types R C recipient last i))

theorem expectation_atoms
    (F : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).State → ℝ) :
    (∑ t, (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).prior t*F t) =
      ∑ ω, atomPrior p r varpi hr hv ω * F (observation R C recipient last ω) :=
  FiniteStateBuilder.build_expectation (atomPrior p r varpi hr hv)
    (observation R C recipient last)
    (TrimmedFiniteStateBuilder.reachable _ _ (locallyPositive p hO R C recipient last r varpi hr hv))
    (atomPayoff R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r) F
end KM.ManyGateNetwork

namespace KM.ProbeNetwork
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeIntegralIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeIntegralPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def networkNormalizer (O A : I → Type) [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
    (R : I) (Q M : ℕ) (ρ varpi : ℝ) :=
  ManyGateNetwork.totalWeight (InputTypes O A R Q) R M
    (ρ/ProbeSeed.normalizer O A R Q ρ) (varpi/ProbeSeed.normalizer O A R Q ρ)

def fullNormalizer (O A : I → Type) [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
    (R : I) (Q M : ℕ) (ρ varpi : ℝ) :=
  ProbeSeed.normalizer O A R Q ρ * networkNormalizer O A R Q M ρ varpi

theorem networkNormalizer_pos {R : I} {Q M : ℕ} {ρ varpi : ℝ}
    (hρ : 0 < ρ) (hv : 0 < varpi) : 0 < networkNormalizer O A R Q M ρ varpi :=
  ManyGateNetwork.totalWeight_pos (div_pos hρ (ProbeSeed.normalizer_pos hρ))
    (div_pos hv (ProbeSeed.normalizer_pos hρ))

theorem fullNormalizer_pos {R : I} {Q M : ℕ} {ρ varpi : ℝ}
    (hρ : 0 < ρ) (hv : 0 < varpi) : 0 < fullNormalizer O A R Q M ρ varpi :=
  mul_pos (ProbeSeed.normalizer_pos hρ) (networkNormalizer_pos hρ hv)

variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)
local instance probeIntegralTypesFintype (i : I) :
    Fintype ((game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Types i) :=
  inferInstanceAs (Fintype ((baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Types i))

theorem prior_expectation
    (F : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State → ℝ) :
    (∑ t, (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).prior t*F t) =
      ((∑ ω : ProbeSeed.Atom O A R Q, ProbeSeed.atomPrior p ρ hρ ω *
          F (seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv ω)) +
        ∑ e : ManyGateNetwork.Extra (InputTypes O A R Q) R M,
          ManyGateNetwork.rawWeight (ProbeSeed.prior p R ρ hρ)
            (ρ/ProbeSeed.normalizer O A R Q ρ) (varpi/ProbeSeed.normalizer O A R Q ρ) (.inr e) *
          F (networkState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv e)) /
        networkNormalizer O A R Q M ρ varpi := by
  change (∑ t, (baseline p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).prior t*F t) = _
  unfold baseline
  rw [ManyGateNetwork.expectation_atoms]
  simp_rw [ManyGateNetwork.atomPrior_mass, div_mul_eq_mul_div]
  rw [← Finset.sum_div, Fintype.sum_sum_type]
  congr 1
  congr 1
  change (∑ v, ProbeSeed.prior p R ρ hρ v *
    F (baseState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv v)) = _
  exact NoisePrior.pushMass_sum (ProbeSeed.atomPrior p ρ hρ).mass (ProbeSeed.observation R)
    (fun v => F (baseState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv v))

theorem probe_numerator_as_integral
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (k : ProbeSeed.Key O A R Q) (a : A C) :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).expectedPayoffNumerator
      σ C (probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv k) a =
      ∑ t, (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).prior t *
        probeIntegrand p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ k a t := by
  unfold Elaboration.expectedPayoffNumerator
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro t _
  simp only [probeIntegrand, mul_ite, mul_zero, Elaboration.interimNumerator]
  rfl

end KM.ProbeNetwork
