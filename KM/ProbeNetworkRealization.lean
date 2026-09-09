import KM.ProbeNetworkMass
import KM.ProbeNetworkGates

noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeRealizationIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeRealizationPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)


/-- One finite game realizes every node and every original own-input probe at
all its BNE, with arbitrary small total raw auxiliary mass. -/
theorem exists_small_network (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow) (hQ : 0 < Q)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (q : ℝ) (hq : 0 < q), (auxiliaryCount O A R Q M : ℝ)*q < τ ∧
      let E := game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv
      E.IsFinite ∧
      (∀ i t, E.IsNormal g i (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv i t)) ∧
      (∀ ω, E.prior (seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv ω) =
        ProbeSeed.rawWeight p q ω/fullNormalizer O A R Q M q varpi) ∧
      E.prior (networkState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv ManyGateNetwork.outputExtra) =
        varpi/fullNormalizer O A R Q M q varpi ∧
      fullNormalizer O A R Q M q varpi = 1+(auxiliaryCount O A R Q M : ℝ)*q+varpi ∧
      (∃ σ : E.Strategy, E.IsBNE σ) ∧
      (∀ σ : E.Strategy, E.IsBNE σ →
        (fun n => σ C (nodeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv n) Chigh) = N.eval (inputVector p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv σ)) ∧
      (∀ σ : E.Strategy, E.IsBNE σ → ∀ k,
        BinaryBestResponse (σ C (probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv k) Chigh)
          (σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv R k.1) k.2.1-threshold R k)) ∧
      (∀ σ : E.Strategy, E.IsBNE σ → ∀ t b,
        |(∑ n : Fin Q, σ C (probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv (t,b,n)) Chigh)/Q-
          σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv R t) b| ≤ 1/Q) := by
  let q : ℝ := τ/(2*((auxiliaryCount O A R Q M : ℝ)+1))
  have hden : 0 < 2*((auxiliaryCount O A R Q M : ℝ)+1) := by positivity
  have hq : 0 < q := div_pos hτ hden
  have hsmall : (auxiliaryCount O A R Q M : ℝ)*q < τ := by
    dsimp [q]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    have hc : (0 : ℝ) ≤ auxiliaryCount O A R Q M := Nat.cast_nonneg _
    nlinarith
  refine ⟨q, hq, hsmall, ?_⟩
  dsimp only
  exact ⟨game_finite p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv, original_normal p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv,
    prior_seed_atom p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv, prior_output p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv, fullNormalizer_eq hq,
    game_bne_exists p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv, every_bne_evaluates p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv hR hC,
    every_bne_probe_binary p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv hC, every_bne_probe_average p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv hC hQ⟩

#print axioms exists_small_network
end KM.ProbeNetwork
