import KM.QuantileActuatorMass
import KM.FeedbackOutputLaw

/-! The generic conditional law on the actual output-state block is exactly
the common-label law already controlled by the quantile actuator.
All identities hold for every strategy, without equilibrium assumptions. -/
noncomputable section
set_option maxHeartbeats 500000
namespace KM.QuantileActuator
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance quantileLawIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileLawPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {K : ℕ}
  (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R)) (Q : ℕ)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ : ℝ) (hρ : 0 < ρ)
  (g : BaseGame I A) {Θ : ℕ}
  (profiles : Fin (K+1) → (h : QuantileExtension.Opponent R) → A h.val)
  (varpi : ℝ) (hv : 0 < varpi) (hΘ : 0 < Θ)

theorem actual_output_mass :
    FeedbackOutputLaw.mass (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) =
      varpi/fullWeight R e Q ρ varpi (Θ := Θ) :=
  output_mass p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ

theorem actual_output_mass_pos :
    0 < FeedbackOutputLaw.mass (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) := by
  rw [actual_output_mass p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ]
  exact div_pos hv (fullWeight_pos R e Q ρ hρ varpi hv hΘ)

/-- Conditioning the physical output block gives the same joint law as
the uniform common-label construction, including arbitrary opponent mixing. -/
theorem actual_output_law
    (hmass : 0 < FeedbackOutputLaw.mass (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ))
    (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy) :
    (fun a => FeedbackOutputLaw.law (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) hmass σ R a) =
      outputLaw p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ := by
  funext a
  change FeedbackOutputLaw.unnormalized (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) σ R a /
    FeedbackOutputLaw.mass (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) = _
  unfold FeedbackOutputLaw.unnormalized
  rw [physical_output_measure p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ a,actual_output_mass p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ]
  have hm := div_ne_zero hv.ne' (fullWeight_pos R e Q ρ hρ varpi hv hΘ).ne'
  exact mul_div_cancel_left₀ _ hm

#print axioms actual_output_mass_pos
#print axioms actual_output_law
end KM.QuantileActuator

