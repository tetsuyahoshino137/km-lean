import KM.ProbeStrategyDomain

noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeScalarIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeScalarPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p


variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) (g : BaseGame I A)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (varpi : ℝ) (hv : 0 < varpi)

/-- Actual scalar Step 3: one finite game, arbitrary small raw auxiliary mass,
all original types normal, an equilibrium, and uniform approximation at every
one of its equilibria. The expression is selected before probe resolution. -/
theorem exists_uniform_scalar_network (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (f : C(strategyDomain O A R, ℝ)) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ (e : Circuit.Expr (Coordinate O A R)) (Q : ℕ) (hQ : 0 < Q)
      (ρ : ℝ) (hρ : 0 < ρ),
      (auxiliaryCount O A R Q (Fintype.card e.Node) : ℝ)*ρ < τ ∧
      let E := game p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv
      E.IsFinite ∧
      (∀ i t, E.IsNormal g i (originalType p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv i t)) ∧
      (∀ ω, E.prior (seedState p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv ω) =
        ProbeSeed.rawWeight p ρ ω/fullNormalizer O A R Q (Fintype.card e.Node) ρ varpi) ∧
      E.prior (networkState p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv ManyGateNetwork.outputExtra) =
        varpi/fullNormalizer O A R Q (Fintype.card e.Node) ρ varpi ∧
      fullNormalizer O A R Q (Fintype.card e.Node) ρ varpi =
        1+(auxiliaryCount O A R Q (Fintype.card e.Node) : ℝ)*ρ+varpi ∧
      (∃ σ : E.Strategy, E.IsBNE σ) ∧
      (∀ σ : E.Strategy, E.IsBNE σ →
        |σ C (nodeType p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv e.outputIndex) Chigh-f (originalPoint p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ)| < ε) := by
  obtain ⟨e, L, hL, hebound, heapprox, Q, hQ, hrobust⟩ :=
    Circuit.exists_robust_expression (strategyDomain O A R) f hf hε
  let ρ : ℝ := τ/(2*((auxiliaryCount O A R Q (Fintype.card e.Node) : ℝ)+1))
  have hden : 0 < 2*((auxiliaryCount O A R Q (Fintype.card e.Node) : ℝ)+1) := by positivity
  have hρ : 0 < ρ := div_pos hτ hden
  have hsmall : (auxiliaryCount O A R Q (Fintype.card e.Node) : ℝ)*ρ < τ := by
    dsimp [ρ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    have hc : (0 : ℝ) ≤ auxiliaryCount O A R Q (Fintype.card e.Node) := Nat.cast_nonneg _
    nlinarith
  refine ⟨e, Q, hQ, ρ, hρ, hsmall, ?_⟩
  dsimp only
  refine ⟨game_finite p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv, original_normal p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv,
    prior_seed_atom p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv, prior_output p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv, fullNormalizer_eq hρ,
    game_bne_exists p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv, ?_⟩
  intro σ hσ
  rw [every_bne_compiled_output p hO R C hRC Chigh Q recipient g e Rhigh Rlow Clow fillerAction ρ varpi hρ hv hR hC σ hσ,
    Circuit.clip01_fixed (hebound _)]
  exact hrobust (originalPoint p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ) (readVector p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ)
    (every_bne_read_error p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv hC hQ σ hσ)

#print axioms exists_uniform_scalar_network
end KM.ProbeNetwork
