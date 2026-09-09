import KM.FeedbackActuatorMergedInputs
import Mathlib.Analysis.SpecificLimits.Basic

/-! A sequence of actual finite simultaneous actuator games after the
time-agent problem and continuous targets have been fixed. Only circuit,
probe, label and prior parameters vary with the implementation index.
Original payoff tables remain arbitrary after the whole sequence is chosen. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.FeedbackActuatorSequence
open Filter Topology TimeAgentFeedback FeedbackActuatorFamily FeedbackActuatorMergedInputs
open scoped BigOperators

def outputTolerance (l : ℕ) : ℝ := 1/((l : ℝ)+1)
def internalTolerance (l : ℕ) : ℝ := 1/((l : ℝ)+1)

theorem outputTolerance_pos (l : ℕ) : 0 < outputTolerance l := by
  unfold outputTolerance
  positivity

theorem internalTolerance_pos (l : ℕ) : 0 < internalTolerance l := by
  unfold internalTolerance
  positivity

theorem outputTolerance_tendsto : Tendsto outputTolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem internalTolerance_tendsto : Tendsto internalTolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The constants are arbitrary fixed real numbers. In the payoff estimate
they may depend on the already fixed finite problem and its payoff bounds. -/
theorem fixed_error_tendsto (B G : ℝ) :
    Tendsto (fun l => B*outputTolerance l+G*internalTolerance l) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_add] using
    (outputTolerance_tendsto.const_mul B).add (internalTolerance_tendsto.const_mul G)

variable {I : Type} [Fintype I] [Nontrivial I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Nontrivial (A i)] {N : ℕ}
local instance feedbackSequenceIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance feedbackSequencePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance feedbackSequenceOpponentDecidableEq (R : I) :
    DecidableEq (QuantileExtension.Opponent R) := fun a b => Classical.propDecidable (a=b)

variable (hN : 0 < N) (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
  (lam : ℝ) (hlam : 0 < lam)

include hN in
theorem weighted_internal_nonneg
    (P : ∀ k : Block S a₀, Parameters (A := A) (N := N) (agent S a₀ k).1) :
    0 ≤ ∑ k, mixWeight S a₀ k*auxMass S a₀ k (P k) := by
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg (mixWeight_pos hN S a₀ k).le
  unfold auxMass
  exact mul_nonneg (Nat.cast_nonneg _) (P k).internal_pos.le

/-- The one sequence is chosen before all original payoff tables and all
equilibria. Every block is evaluated at the restriction of the same actual
merged strategy. The normalizer retains the fixed nonzero output budget. -/
theorem exists_actual_sequence (hhigh : ∀ i, high i ≠ low i)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (hrcont : ∀ c, Continuous (r c)) (hrprob : ∀ c x, IsProbability (r c x))
    (hqcont : ∀ c a, Continuous (fun x => q c x a))
    (hqprob : ∀ c x a, 0 < q c x a ∧ q c x a < 1) :
    ∃ P : ℕ → ∀ k : Block S a₀, Parameters (A := A) (N := N) (agent S a₀ k).1,
      (∀ l, (∑ k, mixWeight S a₀ k*auxMass S a₀ k (P l k)) < internalTolerance l) ∧
      Tendsto (fun l => ∑ k, mixWeight S a₀ k*auxMass S a₀ k (P l k)) atTop (𝓝 0) ∧
      (∀ l, 0 < mergedNormalizer hN S a₀ lam (P l)) ∧
      (∀ l, mergedNormalizer hN S a₀ lam (P l) =
        1+(∑ k, mixWeight S a₀ k*auxMass S a₀ k (P l k))+
          RealizationMassAccounting.outputMass (commonPrior N hN) (fun _ => S)
            (fun i => Fintype.card (A i)) lam) ∧
      ∀ l, ∀ u : I → ActionProfile I A →
          MergedState hN S a₀ high low lam hlam (P l) → ℝ,
        (mergedGame hN S a₀ high low lam hlam (P l) u).IsFinite ∧
        (∀ i, Function.Injective
          (originalEmbedding hN S a₀ high low lam hlam (P l) u i)) ∧
        (∀ t : I → Types I A N,
          (mergedGame hN S a₀ high low lam hlam (P l) u).prior
            (fun i => originalEmbedding hN S a₀ high low lam hlam (P l) u i (t i)) =
            commonPrior N hN t/mergedNormalizer hN S a₀ lam (P l)) ∧
        (∀ i ti, 0 < (mergedGame hN S a₀ high low lam hlam (P l) u).marginal i ti) ∧
        (∃ σ, (mergedGame hN S a₀ high low lam hlam (P l) u).IsBNE σ) ∧
        (∀ σ, (mergedGame hN S a₀ high low lam hlam (P l) u).IsBNE σ → ∀ k,
          tv (outputLaw hN S a₀ high low lam hlam k (P l k)
            (componentRestriction hN S a₀ high low lam hlam (P l) u σ k))
            (target S a₀ high low r q k
              (mergedOriginalStrategy hN S a₀ high low lam hlam (P l) u σ)) <
                outputTolerance l) := by
  have hex (l : ℕ) := exists_simultaneous_outputs hN S a₀ high low lam hlam hhigh
    r q hrcont hrprob hqcont hqprob (outputTolerance_pos l) (internalTolerance_pos l)
  choose P haux happ using hex
  refine ⟨P,haux,?_,?_,?_,?_⟩
  · exact squeeze_zero (fun l => weighted_internal_nonneg hN S a₀ (P l))
      (fun l => (haux l).le) internalTolerance_tendsto
  · intro l
    exact mergedNormalizer_pos hN S a₀ lam hlam (P l)
  · intro l
    exact mergedNormalizer_eq hN S a₀ lam (P l)
  · intro l u
    exact ⟨mergedGame_finite hN S a₀ high low lam hlam (P l) u,
      originalEmbedding_injective hN S a₀ high low lam hlam (P l) u,
      merged_original_prior hN S a₀ high low lam hlam (P l) u,
      (mergedGame hN S a₀ high low lam hlam (P l) u).positive_marginal,
      mergedGame_bne_exists hN S a₀ high low lam hlam (P l) u,happ l u⟩

#print axioms fixed_error_tendsto
#print axioms exists_actual_sequence
end KM.FeedbackActuatorSequence
