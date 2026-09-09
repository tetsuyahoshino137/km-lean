import KM.FeedbackActuatorFamily
import KM.QuantileActuatorBlocks
import KM.FiniteComponentMergeNormalization

/-! Actual simultaneous actuator family, merged using raw weights and one
common original type space. The original payoff table remains arbitrary
here; helper incentives and all simultaneous output approximations survive. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace KM.FeedbackActuatorMergedInputs
open scoped BigOperators
open TimeAgentFeedback FeedbackActuatorFamily
variable {I : Type} [Fintype I] [Nontrivial I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Nontrivial (A i)] {N : ℕ}
local instance feedbackMergedIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance feedbackMergedPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance feedbackMergedOpponentDecidableEq (R : I) :
    DecidableEq (QuantileExtension.Opponent R) := fun a b => Classical.propDecidable (a=b)
variable (hN : 0 < N) (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
  (lam : ℝ) (hlam : 0 < lam)
  (P : ∀ k : Block S a₀, Parameters (A := A) (N := N) (agent S a₀ k).1)

abbrev components (k : Block S a₀) : Elaboration I A :=
  component hN S a₀ high low lam hlam k (P k)
abbrev originals (k : Block S a₀) (i : I) :=
  originalType hN S a₀ high low lam hlam k (P k) i
abbrev outputs (k : Block S a₀) := outputState hN S a₀ high low lam hlam k (P k)

theorem outputs_injective (k : Block S a₀) :
    Function.Injective (outputs hN S a₀ high low lam hlam P k) :=
  QuantileActuator.outputState_injective (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 (P k).expr (P k).probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ (P k).internalMass (P k).internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) (P k).label_pos

theorem output_opponent_nonoriginal (k : Block S a₀) (m : Fin (P k).labelCount)
    (i : QuantileExtension.Opponent (agent S a₀ k).1) :
    outputs hN S a₀ high low lam hlam P k m i.val ∉
      Set.range (originals hN S a₀ high low lam hlam P k i.val) :=
  QuantileActuator.output_opponent_nonoriginal (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 (P k).expr (P k).probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ (P k).internalMass (P k).internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) (P k).label_pos m i

theorem outputs_private (k : Block S a₀) (m : Fin (P k).labelCount) :
    ∃ i, outputs hN S a₀ high low lam hlam P k m i ∉
      Set.range (originals hN S a₀ high low lam hlam P k i) :=
  ⟨otherPlayer (agent S a₀ k).1,
    output_opponent_nonoriginal hN S a₀ high low lam hlam P k m
      ⟨otherPlayer (agent S a₀ k).1,Ne.symm (otherPlayer_ne _)⟩⟩

theorem output_recipient (k : Block S a₀) (m : Fin (P k).labelCount) :
    outputs hN S a₀ high low lam hlam P k m (agent S a₀ k).1 =
      originals hN S a₀ high low lam hlam P k (agent S a₀ k).1 (agent S a₀ k).2 :=
  QuantileActuator.output_recipient (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 (P k).expr (P k).probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ (P k).internalMass (P k).internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) (P k).label_pos m

theorem output_original_iff (k : Block S a₀) (m : Fin (P k).labelCount)
    (i : I) (t : Types I A N) :
    outputs hN S a₀ high low lam hlam P k m i =
      originals hN S a₀ high low lam hlam P k i t ↔ agent S a₀ k = ⟨i,t⟩ := by
  by_cases hi : i=(agent S a₀ k).1
  · subst i
    rw [output_recipient hN S a₀ high low lam hlam P,
      (originalType_injective hN S a₀ high low lam hlam k (P k) _).eq_iff]
    change (agent S a₀ k).2=t ↔
      (⟨(agent S a₀ k).1,(agent S a₀ k).2⟩ : Agent I A N)=⟨(agent S a₀ k).1,t⟩
    constructor
    · intro h
      exact Sigma.ext rfl (heq_of_eq h)
    · intro h
      exact congrArg (fun c : Agent I A N => c.2) h
  · constructor
    · intro he
      exact (output_opponent_nonoriginal hN S a₀ high low lam hlam P k m ⟨i,hi⟩
        ⟨t,he.symm⟩).elim
    · intro he
      exact (hi (congrArg Sigma.fst he).symm).elim

abbrev rawWeights : DiscreteProb (Block S a₀) := mixPrior hN S a₀
abbrev componentWeights (k : Block S a₀) : ℝ := normalizer hN S a₀ lam k (P k)
def mergedNormalizer : ℝ :=
  FiniteComponentMerge.rawNormalizer (rawWeights hN S a₀) (componentWeights hN S a₀ lam P)

def mergeWeights : DiscreteProb (Block S a₀) :=
  FiniteComponentMerge.normalizedWeights (rawWeights hN S a₀) (componentWeights hN S a₀ lam P)
    (fun k => normalizer_pos hN S a₀ lam hlam k (P k))

theorem mergeWeights_pos (k : Block S a₀) : 0 < mergeWeights hN S a₀ lam hlam P k :=
  FiniteComponentMerge.normalizedWeights_pos _ (mixWeight_pos hN S a₀)
    _ (fun k => normalizer_pos hN S a₀ lam hlam k (P k)) k

abbrev MergedState := FiniteComponentMerge.State (components hN S a₀ high low lam hlam P)
  (originals hN S a₀ high low lam hlam P)

def mergedGame (u : I → ActionProfile I A → MergedState hN S a₀ high low lam hlam P → ℝ) :
    Elaboration I A :=
  FiniteComponentMerge.game (components hN S a₀ high low lam hlam P)
    (originals hN S a₀ high low lam hlam P)
    (fun k => originalType_injective hN S a₀ high low lam hlam k (P k))
    (mergeWeights hN S a₀ lam hlam P) (mergeWeights_pos hN S a₀ lam hlam P) u

variable (u : I → ActionProfile I A → MergedState hN S a₀ high low lam hlam P → ℝ)

instance mergedGame_types_fintype (i : I) :
    Fintype ((mergedGame hN S a₀ high low lam hlam P u).Types i) := by
  unfold mergedGame
  infer_instance

theorem mergedGame_finite : (mergedGame hN S a₀ high low lam hlam P u).IsFinite :=
  fun _ => inferInstance

theorem mergedGame_bne_exists : ∃ σ, (mergedGame hN S a₀ high low lam hlam P u).IsBNE σ :=
  (mergedGame hN S a₀ high low lam hlam P u).bne_exists
    (mergedGame_finite hN S a₀ high low lam hlam P u)

def originalEmbedding (i : I) (t : Types I A N) :
    (mergedGame hN S a₀ high low lam hlam P u).Types i := .inl t

def mergedOriginalStrategy (σ : (mergedGame hN S a₀ high low lam hlam P u).Strategy) :
    Strategy I A N := FeedbackImplementation.originalRestriction _
      (originalEmbedding hN S a₀ high low lam hlam P u) σ

def componentRestriction (σ : (mergedGame hN S a₀ high low lam hlam P u).Strategy)
    (k : Block S a₀) : (components hN S a₀ high low lam hlam P k).Strategy :=
  FiniteComponentMerge.restriction (components hN S a₀ high low lam hlam P)
    (originals hN S a₀ high low lam hlam P)
    (fun k => originalType_injective hN S a₀ high low lam hlam k (P k))
    (mergeWeights hN S a₀ lam hlam P) (mergeWeights_pos hN S a₀ lam hlam P) u σ k

theorem originalEmbedding_injective (i : I) :
    Function.Injective (originalEmbedding hN S a₀ high low lam hlam P u i) :=
  Sum.inl_injective

include hlam in
theorem mergedNormalizer_pos : 0 < mergedNormalizer hN S a₀ lam P :=
  FiniteComponentMerge.rawNormalizer_pos _ _ (fun k => normalizer_pos hN S a₀ lam hlam k (P k))

theorem mergedNormalizer_eq : mergedNormalizer hN S a₀ lam P =
    1+(∑ k, mixWeight S a₀ k * auxMass S a₀ k (P k)) +
      RealizationMassAccounting.outputMass (commonPrior N hN) (fun _ => S)
        (fun i => Fintype.card (A i)) lam := by
  rw [← sum_physicalMass hN S a₀ lam]
  exact FiniteComponentMerge.rawNormalizer_requested_outputs (rawWeights hN S a₀)
    (mixWeight_pos hN S a₀) _ _ _ (fun k => normalizer_eq hN S a₀ lam k (P k))

theorem merged_original_prior (t : I → Types I A N) :
    (mergedGame hN S a₀ high low lam hlam P u).prior
      (fun i => originalEmbedding hN S a₀ high low lam hlam P u i (t i)) =
      commonPrior N hN t / mergedNormalizer hN S a₀ lam P := by
  exact FiniteComponentMerge.original_prior_of_common_raw
    (components hN S a₀ high low lam hlam P) (originals hN S a₀ high low lam hlam P)
    (fun k => originalType_injective hN S a₀ high low lam hlam k (P k))
    (rawWeights hN S a₀) (componentWeights hN S a₀ lam P)
    (fun k => normalizer_pos hN S a₀ lam hlam k (P k)) (commonPrior N hN)
    (fun k t => original_prior hN S a₀ high low lam hlam k (P k) t) t

theorem originalStrategy_restriction (σ : (mergedGame hN S a₀ high low lam hlam P u).Strategy)
    (k : Block S a₀) :
    originalStrategy hN S a₀ high low lam hlam k (P k)
      (componentRestriction hN S a₀ high low lam hlam P u σ k) =
      mergedOriginalStrategy hN S a₀ high low lam hlam P u σ := by
  apply Subtype.ext
  funext c a
  change σ c.1 (FiniteComponentMerge.embedType
    (components hN S a₀ high low lam hlam P) (originals hN S a₀ high low lam hlam P)
      k c.1 (originals hN S a₀ high low lam hlam P k c.1 c.2)) a = σ c.1 (.inl c.2) a
  rw [FiniteComponentMerge.embedType_original _ _
    (fun k => originalType_injective hN S a₀ high low lam hlam k (P k))]

theorem every_bne_restricts (σ : (mergedGame hN S a₀ high low lam hlam P u).Strategy)
    (hσ : (mergedGame hN S a₀ high low lam hlam P u).IsBNE σ) (k : Block S a₀) :
    (components hN S a₀ high low lam hlam P k).IsBNE
      (componentRestriction hN S a₀ high low lam hlam P u σ k) :=
  FiniteComponentMerge.restriction_bne
    (components hN S a₀ high low lam hlam P) (originals hN S a₀ high low lam hlam P)
    (fun k => originalType_injective hN S a₀ high low lam hlam k (P k))
    (mergeWeights hN S a₀ lam hlam P) (mergeWeights_pos hN S a₀ lam hlam P) u σ
    (fun k i t => original_normal hN S a₀ high low lam hlam k (P k) i t) hσ k

theorem every_bne_simultaneous_outputs
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ) {α : ℝ}
    (happrox : ∀ k σ, (component hN S a₀ high low lam hlam k (P k)).IsBNE σ →
      tv (outputLaw hN S a₀ high low lam hlam k (P k) σ)
        (target S a₀ high low r q k (originalStrategy hN S a₀ high low lam hlam k (P k) σ)) < α)
    (σ : (mergedGame hN S a₀ high low lam hlam P u).Strategy)
    (hσ : (mergedGame hN S a₀ high low lam hlam P u).IsBNE σ) (k : Block S a₀) :
    tv (outputLaw hN S a₀ high low lam hlam k (P k)
      (componentRestriction hN S a₀ high low lam hlam P u σ k))
      (target S a₀ high low r q k (mergedOriginalStrategy hN S a₀ high low lam hlam P u σ)) < α := by
  have ha := happrox k (componentRestriction hN S a₀ high low lam hlam P u σ k)
    (every_bne_restricts hN S a₀ high low lam hlam P u σ hσ k)
  rwa [originalStrategy_restriction hN S a₀ high low lam hlam P u σ k] at ha

/-- A closed simultaneous construction: first choose the entire finite
family, then any original payoff table and any BNE of the one merged game.
The approximation premise of the preceding local theorem is now discharged. -/
theorem exists_simultaneous_outputs (hhigh : ∀ i, high i ≠ low i)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (hrcont : ∀ c, Continuous (r c)) (hrprob : ∀ c x, IsProbability (r c x))
    (hqcont : ∀ c a, Continuous (fun x => q c x a))
    (hqprob : ∀ c x a, 0 < q c x a ∧ q c x a < 1)
    {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    ∃ P : ∀ k : Block S a₀, Parameters (A := A) (N := N) (agent S a₀ k).1,
      (∑ k, mixWeight S a₀ k * auxMass S a₀ k (P k)) < τ ∧
      ∀ u : I → ActionProfile I A → MergedState hN S a₀ high low lam hlam P → ℝ,
        ∀ σ, (mergedGame hN S a₀ high low lam hlam P u).IsBNE σ → ∀ k,
          tv (outputLaw hN S a₀ high low lam hlam k (P k)
            (componentRestriction hN S a₀ high low lam hlam P u σ k))
            (target S a₀ high low r q k
              (mergedOriginalStrategy hN S a₀ high low lam hlam P u σ)) < α := by
  obtain ⟨P,haux,ha⟩ := exists_component_family hN S a₀ high low hhigh lam hlam
    r q hrcont hrprob hqcont hqprob hα hτ
  refine ⟨P,weighted_auxMass_lt hN S a₀ P haux,?_⟩
  intro u σ hσ k
  exact every_bne_simultaneous_outputs hN S a₀ high low lam hlam P u r q ha σ hσ k

#print axioms outputs_injective
#print axioms output_original_iff
#print axioms mergedGame_bne_exists
#print axioms merged_original_prior
#print axioms originalStrategy_restriction
#print axioms every_bne_restricts
#print axioms exists_simultaneous_outputs
end KM.FeedbackActuatorMergedInputs
