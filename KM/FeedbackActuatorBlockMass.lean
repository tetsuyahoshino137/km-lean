import KM.FeedbackActuatorMergedInputs
import KM.QuantileActuatorBlocks
import KM.QuantileActuatorOutputLaw
import KM.FeedbackMergedResidualMass

/-! Actual family instances of output mass, residual mass, and output law.
These are identities of the constructed prior and strategies, not incentive
or equilibrium assumptions. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.FeedbackActuatorBlockMass
open scoped BigOperators
open TimeAgentFeedback FeedbackActuatorFamily FeedbackActuatorMergedInputs
variable {I : Type} [Fintype I] [Nontrivial I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Nontrivial (A i)] {N : ℕ}
local instance feedbackBlockMassIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance feedbackBlockMassPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance feedbackBlockMassOpponentDecidableEq (R : I) :
    DecidableEq (QuantileExtension.Opponent R) := fun a b => Classical.propDecidable (a=b)
variable (hN : 0 < N) (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
  (lam : ℝ) (hlam : 0 < lam)
  (P : ∀ k : Block S a₀, Parameters (A := A) (N := N) (agent S a₀ k).1)
  (k : Block S a₀)

theorem family_output_mass :
    FeedbackOutputLaw.mass (components hN S a₀ high low lam hlam P k)
      (outputs hN S a₀ high low lam hlam P k) =
        (physicalMass hN S a₀ lam k/mixWeight S a₀ k)/normalizer hN S a₀ lam k (P k) :=
  QuantileActuator.actual_output_mass (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 (P k).expr (P k).probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ (P k).internalMass (P k).internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) (P k).label_pos

theorem family_output_mass_pos :
    0 < FeedbackOutputLaw.mass (components hN S a₀ high low lam hlam P k)
      (outputs hN S a₀ high low lam hlam P k) := by
  rw [family_output_mass hN S a₀ high low lam hlam P k]
  exact div_pos (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k))
    (normalizer_pos hN S a₀ lam hlam k (P k))

theorem family_residual_mass :
    FeedbackMergedPayoff.componentResidualMass (components hN S a₀ high low lam hlam P)
      (originals hN S a₀ high low lam hlam P) (outputs hN S a₀ high low lam hlam P) k =
        auxMass S a₀ k (P k)/normalizer hN S a₀ lam k (P k) := by
  have he := QuantileActuator.residualMass_eq (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 (P k).expr (P k).probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ (P k).internalMass (P k).internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) (P k).label_pos
  simpa only [FeedbackMergedPayoff.componentResidualMass,QuantileActuator.residualMass,
    ite_to_classical] using he

theorem family_actual_law_eq
    (hm : 0 < FeedbackOutputLaw.mass (components hN S a₀ high low lam hlam P k)
      (outputs hN S a₀ high low lam hlam P k))
    (σ : (components hN S a₀ high low lam hlam P k).Strategy) :
    (fun a => FeedbackOutputLaw.law (components hN S a₀ high low lam hlam P k)
      (outputs hN S a₀ high low lam hlam P k) hm σ (agent S a₀ k).1 a) =
        outputLaw hN S a₀ high low lam hlam k (P k) σ :=
  QuantileActuator.actual_output_law (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 (P k).expr (P k).probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ (P k).internalMass (P k).internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) (P k).label_pos hm σ

#print axioms family_output_mass
#print axioms family_output_mass_pos
#print axioms family_residual_mass
#print axioms family_actual_law_eq
end KM.FeedbackActuatorBlockMass

