import KM.QuantileActuatorMass

noncomputable section
set_option maxHeartbeats 1500000
namespace KM.QuantileActuator
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance quantileActualInterfacesIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileActualInterfacesPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {K : ℕ}
  (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R)) (Q : ℕ)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ : ℝ) (hρ : 0 < ρ)

variable (g : BaseGame I A) {Θ : ℕ}
  (profiles : Fin (K+1) → (h : QuantileExtension.Opponent R) → A h.val)
  (varpi : ℝ) (hv : 0 < varpi) (hΘ : 0 < Θ)

theorem originalPoint_own (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy) (t : O R) (b : A R) :
    (originalPoint p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ).val (.inl (t,b)) = σ R (originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ R t) b := rfl

theorem originalPoint_other (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy) (s : ManyGateNetwork.Source O R) (b : A s.1) :
    (originalPoint p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ).val (.inr ⟨s,b⟩) = σ s.1 (originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ s.1 s.2) b := rfl

theorem output_recipient (m : Fin Θ) : outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m R = originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ R recipient :=
  QuantileExtension.observation_output_R _ _ _ _ _ m

theorem outputState_injective : Function.Injective (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ) := by
  intro m n he
  have hh := TrimFreshTypes.observe_injective _ _
    (QuantileExtension.rawObserve_injective (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) hRC) he
  exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hh))

theorem output_ne_original (m : Fin Θ) (t : ∀ i, O i) :
    outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m ≠ (fun i => originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ i (t i)) := by
  intro he
  have hC := congrFun he C
  have ho := QuantileExtension.observation_output_opponent (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C
    (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) m ⟨C,Ne.symm hRC⟩
  change outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m C = _ at ho
  rw [ho] at hC
  exact Sum.noConfusion hC

#print axioms originalPoint_own
#print axioms outputState_injective
#print axioms output_ne_original
end KM.QuantileActuator
