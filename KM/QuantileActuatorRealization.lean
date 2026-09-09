import KM.QuantileActuatorEvaluation
import KM.QuantileActuatorMass

/-! A complete single-recipient common-label actuator for arbitrary continuous
correlated opponent targets, constructed with all constants fixed before BNEs. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace KM.QuantileActuator
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance quantileRealizationIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileRealizationPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) (g : BaseGame I A)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  {K : ℕ}
local instance quantileRealizationOpponentDecidableEq : DecidableEq (QuantileExtension.Opponent R) := fun a b => Classical.propDecidable (a=b)
variable (c : Fin (K+1) ≃ ((h : QuantileExtension.Opponent R) → A h.val))
  (varpi : ℝ) (hv : 0 < varpi)

/-- One finite actual elaboration, with the original prior fixed up to its
single common normalizer, and the common-label output uniformly accurate
at every one of its equilibria. The dummy baseline output is included in τ. -/
theorem exists_uniform_actuator (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (target : C(ProbeNetwork.strategyDomain O A R, ((h : QuantileExtension.Opponent R) → A h.val) → ℝ))
    (htarget : ∀ x, IsProbability (target x)) {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    ∃ (γ : ℝ) (hγ : 0 < γ)
      (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R))
      (Q : ℕ) (hQ : 0 < Q) (Θ : ℕ) (hΘ : 0 < Θ) (ρ : ℝ) (hρ : 0 < ρ),
      (auxiliaryCount O A R e Q Θ : ℝ)*ρ < τ ∧
      2*(K : ℝ)*γ+3*(K : ℝ)/Θ < α ∧
      (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ).IsFinite ∧
      (∀ i, Function.Injective (originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ i)) ∧
      (∀ i t, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ).IsNormal g i (originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ i t)) ∧
      (∀ t, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ).prior (fun i => originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ i (t i)) =
        p t/fullWeight R e Q ρ varpi (Θ := Θ)) ∧
      fullWeight R e Q ρ varpi (Θ := Θ) = 1+(auxiliaryCount O A R e Q Θ : ℝ)*ρ+varpi ∧
      (∀ m, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ).prior (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ m) = (varpi/Θ)/fullWeight R e Q ρ varpi (Θ := Θ)) ∧
      (∃ σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ).Strategy, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ).IsBNE σ) ∧
      ∀ σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ).Strategy, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ).IsBNE σ →
        tv (outputLaw p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ σ) (target (originalPoint p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ σ)) < α := by
  obtain ⟨γ,hγ,Θ,hΘ,hprecision⟩ := OutputLabels.exists_joint_quantile_parameters K hα
  obtain ⟨e,Q,hQ,hebound,heapprox⟩ :=
    OutputLabels.exists_cumulative_circuits (ProbeNetwork.strategyDomain O A R)
      (targetCoordinates R c target) (targetCoordinates_probability R c target htarget) hγ
  let ρ := QuantileActuatorMass.chosenInternalMass (baseCount O A R e Q)
    (QuantileExtension.auxiliaryCount R Θ K) τ
  have hρ : 0 < ρ := QuantileActuatorMass.chosenInternalMass_pos _ _ hτ
  have hsmall : (auxiliaryCount O A R e Q Θ : ℝ)*ρ < τ :=
    QuantileActuatorMass.chosenInternalMass_bound _ _ hτ
  refine ⟨γ,hγ,e,Q,hQ,Θ,hΘ,ρ,hρ,hsmall,hprecision,game_finite p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ,
    originalType_injective p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ,original_normal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ,original_prior p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ,
    fullWeight_eq R e Q ρ hρ varpi hΘ,output_prior p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ,bne_exists p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ,?_⟩
  intro σ hσ
  exact (every_bne_joint_tv p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g varpi hv hΘ c hR hC hQ target htarget hebound hγ.le heapprox σ hσ).trans_lt hprecision

#print axioms exists_uniform_actuator
end KM.QuantileActuator
