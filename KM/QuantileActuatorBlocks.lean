import KM.QuantileActuatorInterfaces
import KM.FiniteBlockMass

noncomputable section
set_option maxHeartbeats 500000
namespace KM.QuantileActuator
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance quantileActualBlocksIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileActualBlocksPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {K : ℕ}
  (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R)) (Q : ℕ)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ : ℝ) (hρ : 0 < ρ)

variable (g : BaseGame I A) {Θ : ℕ}
  (profiles : Fin (K+1) → (h : QuantileExtension.Opponent R) → A h.val)
  (varpi : ℝ) (hv : 0 < varpi) (hΘ : 0 < Θ)

local instance blockTypesFintype (i : I) : Fintype ((game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Types i) :=
  inferInstanceAs (Fintype ((baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ).Types i ⊕ QuantileExtension.FreshTypes (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (Θ := Θ) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) i))

abbrev originalState (t : ∀ i, O i) : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).State := fun i => originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ i (t i)

theorem originalState_injective : Function.Injective (originalState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) := by
  intro t u h
  funext i
  exact originalType_injective p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ i (congrFun h i)

theorem original_mass : (∑ t : ∀ i, O i, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior (originalState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ t)) =
    1/fullWeight R e Q ρ varpi (Θ := Θ) := by
  simp_rw [original_prior p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ]
  rw [← Finset.sum_div,p.finite_total]

/-- Actual mass of every state other than an original state or a designated
common-label output state. This includes the baseline dummy output. -/
def residualMass : ℝ := ∑ t : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).State,
  if t ∉ Set.range (originalState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) ∧ t ∉ Set.range (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ)
    then (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior t else 0

theorem residualMass_eq : residualMass p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ =
    (auxiliaryCount O A R e Q Θ : ℝ)*ρ/fullWeight R e Q ρ varpi (Θ := Θ) := by
  have he := KM.residual_mass_eq (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior.mass
    ⟨(game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior.nonneg,(game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior.finite_total⟩
    (originalState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) (originalState_injective p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ)
    (outputState_injective p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) (fun t m => Ne.symm (output_ne_original p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m t))
  have hh : residualMass p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ =
      1-(∑ t, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior (originalState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ t))-
        (∑ m, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m)) := by
    unfold residualMass
    simpa only [ite_to_classical] using he
  rw [hh,original_mass p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ,output_mass p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ]
  have hW := ne_of_gt (fullWeight_pos R e Q ρ hρ varpi hv hΘ)
  field_simp
  rw [fullWeight_eq R e Q ρ hρ varpi hΘ]
  ring

theorem residual_rawMass_lt {τ : ℝ} (hsmall : (auxiliaryCount O A R e Q Θ : ℝ)*ρ < τ) :
    fullWeight R e Q ρ varpi (Θ := Θ)*residualMass p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ < τ := by
  rw [residualMass_eq p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ]
  have hW := ne_of_gt (fullWeight_pos R e Q ρ hρ varpi hv hΘ)
  have he (z : ℝ) : fullWeight R e Q ρ varpi (Θ := Θ)*(z/fullWeight R e Q ρ varpi (Θ := Θ))=z := by field_simp
  rw [he]
  exact hsmall

/-- For any recipient own action, substitute its opponent payoff function
for V. This is the actual output-state contribution, without a BNE premise. -/
theorem output_payoff_sum (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy)
    (V : ((h : QuantileExtension.Opponent R) → A h.val) → ℝ) :
    (∑ m : Fin Θ, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m) *
      ∑ a : ((h : QuantileExtension.Opponent R) → A h.val),
        (∏ h : QuantileExtension.Opponent R, σ h.val (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m h.val) (a h))*V a) =
      (varpi/fullWeight R e Q ρ varpi (Θ := Θ)) *
        ∑ a, outputLaw p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ a*V a := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,physical_output_measure p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ]

theorem output_opponent_nonoriginal (m : Fin Θ) (h : QuantileExtension.Opponent R) :
    outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m h.val ∉ Set.range (originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ h.val) := by
  rintro ⟨t,ht⟩
  have ho := QuantileExtension.observation_output_opponent (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C
    (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) m h
  change outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m h.val = _ at ho
  rw [ho] at ht
  exact Sum.noConfusion ht

#print axioms residualMass_eq
#print axioms residual_rawMass_lt
#print axioms output_payoff_sum
end KM.QuantileActuator
