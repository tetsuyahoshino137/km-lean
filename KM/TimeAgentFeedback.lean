import KM.GoodTypes
import KM.FeedbackExistence

/-!
# The actual finite time-agent feedback problem

Source: `260908main5.tex`, lines 343–364, 402–455 and 459–523.
The common prior and types are fixed before strategies. The evaluation map
uses the actual finite prefix conditional expectation and permits arbitrary
history-dependent behavior. Only continuity of the fixed map V is needed
for existence; no PDE or noise comparison conclusion is asserted here.
-/

set_option maxHeartbeats 800000

noncomputable section
namespace KM.TimeAgentFeedback

open NoisePrior NoiseMoments Regularization
open scoped BigOperators

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance timeAgentFeedbackDecidableEq : DecidableEq I := Classical.decEq I
local instance timeAgentFeedbackPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Coordinate (I : Type) (A : I → Type) := (i : I) × A i
local instance timeAgentFeedbackCoordinateDecidableEq : DecidableEq (Coordinate I A) := Classical.decEq _

abbrev StateSpace (I : Type) (A : I → Type) := EuclideanSpace ℝ (Coordinate I A)
abbrev Types (I : Type) (A : I → Type) (N : ℕ) := PrefixType (Coordinate I A) N
abbrev Path (I : Type) (A : I → Type) (N : ℕ) := NoisePath (Coordinate I A) N

/-- This prior depends on I,A,N only, before any strategy or map V is introduced. -/
def commonPrior (N : ℕ) (hN : 0 < N) : DiscreteProb (I → Types I A N) :=
  prior N hN

theorem commonPrior_probability {N : ℕ} (hN : 0 < N) :
    IsProbability (commonPrior (I := I) (A := A) N hN).mass :=
  prior_probability hN

theorem commonPrior_positive_marginal {N : ℕ} (hN : 0 < N) (i : I) (t : Types I A N) :
    0 < typeMarginal I (commonPrior N hN) i t := prior_positive_marginal hN i t

/-- One feedback coordinate for each original player and each observed prefix type. -/
abbrev Agent (I : Type) (A : I → Type) (N : ℕ) := (i : I) × Types I A N

abbrev Strategy (I : Type) (A : I → Type) [∀ i, Fintype (A i)] (N : ℕ) :=
  FeedbackExistence.strategySet (fun c : Agent I A N => A c.1)

/-- The actual finite product of behavioral simplexes is compact. -/
theorem strategy_compact {N : ℕ} [∀ i, Nonempty (A i)] :
    IsCompact (Strategy I A N) := FeedbackExistence.strategySet_compact

instance strategyCompactSpace {N : ℕ} [∀ i, Nonempty (A i)] : CompactSpace (Strategy I A N) :=
  isCompact_iff_compactSpace.mp strategy_compact

/-- The player's block of empirical action probabilities on one fixed noise path. -/
def dateBlock {N : ℕ} (x : Strategy I A N) (ω : Path I A N) (i : I) (a : A i) : ℝ :=
  ∑ k : Fin N, dateWeight N k * x.val ⟨i, observe ω k⟩ a

/-- The actual Z^N(x), in the Euclidean space of all player/action coordinates. -/
def Z {N : ℕ} (x : Strategy I A N) (ω : Path I A N) : StateSpace I A :=
  WithLp.toLp 2 (fun c => dateBlock x ω c.1 c.2)

theorem dateBlock_simplex {N : ℕ} (hN : 0 < N) (x : Strategy I A N)
    (ω : Path I A N) (i : I) : Simplex (dateBlock x ω i) := by
  change IsProbability (actionMeasure (dateWeight N)
    (fun (k : Fin N) (a : A i) => x.val ⟨i, observe ω k⟩ a))
  exact actionMeasure_isProbability (uniformDateWeight_isProbability hN)
    (fun k => x.property ⟨i, observe ω k⟩)

theorem Z_block_simplex {N : ℕ} (hN : 0 < N) (x : Strategy I A N) (ω : Path I A N) :
    ∀ i, Simplex (fun a => Z x ω ⟨i, a⟩) :=
  dateBlock_simplex hN x ω

/-- The terminal state includes the actual normalized fair-bit walk. -/
def terminalState {N : ℕ} (ν : ℝ) (x : Strategy I A N) (ω : Path I A N) : StateSpace I A :=
  Z x ω + ν • terminalWalk ω

/-- The exact conditional evaluation vector w, including −2ηx at the own type. -/
def feedback {N : ℕ} (V : StateSpace I A → StateSpace I A) (ν η : ℝ)
    (x : Strategy I A N) (c : Agent I A N) (a : A c.1) : ℝ :=
  prefixConditionalMean c.2 (fun ω => V (terminalState ν x ω) ⟨c.1, a⟩) -
    2 * η * x.val c a

theorem strategy_coordinate_continuous {N : ℕ} (c : Agent I A N) (a : A c.1) :
    Continuous (fun x : Strategy I A N => x.val c a) := by
  exact (continuous_apply a).comp ((continuous_apply c).comp continuous_subtype_val)

theorem dateBlock_continuous {N : ℕ} (ω : Path I A N) (i : I) (a : A i) :
    Continuous (fun x : Strategy I A N => dateBlock x ω i a) := by
  unfold dateBlock
  apply continuous_finset_sum
  intro k _
  exact continuous_const.mul (strategy_coordinate_continuous ⟨i, observe ω k⟩ a)

theorem Z_continuous {N : ℕ} (ω : Path I A N) :
    Continuous (fun x : Strategy I A N => Z x ω) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro c
  exact dateBlock_continuous ω c.1 c.2

theorem terminalState_continuous {N : ℕ} (ν : ℝ) (ω : Path I A N) :
    Continuous (fun x : Strategy I A N => terminalState ν x ω) :=
  (Z_continuous ω).add continuous_const

/-- Continuity of the finite prefix average in arbitrary continuous inputs. -/
theorem prefixMean_continuous {N : ℕ} {X : Type} [TopologicalSpace X]
    (t : Types I A N) (f : X → Path I A N → ℝ) (hf : ∀ ω, Continuous (fun x => f x ω)) :
    Continuous (fun x => prefixConditionalMean t (f x)) := by
  unfold prefixConditionalMean
  apply Continuous.div_const
  apply continuous_finset_sum
  intro ω _
  by_cases hω : ω ∈ prefixEvent t
  · simp only [if_pos hω]
    exact continuous_const.mul (hf ω)
  · simp only [if_neg hω]
    exact continuous_const

theorem feedback_continuous {N : ℕ} (V : StateSpace I A → StateSpace I A)
    (hV : Continuous V) (ν η : ℝ) : Continuous (feedback (N := N) V ν η) := by
  apply continuous_pi
  intro c
  apply continuous_pi
  intro a
  apply Continuous.sub
  · apply prefixMean_continuous c.2
    intro ω
    exact (PiLp.continuous_apply 2 (fun _ : Coordinate I A => ℝ) ⟨c.1, a⟩).comp (hV.comp (terminalState_continuous ν ω))
  · exact continuous_const.mul (strategy_coordinate_continuous c a)

/-- Support comparisons hold the candidate evaluation vector fixed. -/
def IsFeedbackEquilibrium {N : ℕ} (V : StateSpace I A → StateSpace I A) (ν η : ℝ)
    (x : Strategy I A N) : Prop := ∀ c, supportMax (x.val c) (feedback V ν η x c)

/-- Every actual finite time-agent problem has an equilibrium for continuous V.
The parameter hN records the source's positive number of dates. -/
theorem feedback_equilibrium_exists {N : ℕ} (_hN : 0 < N) [∀ i, Nonempty (A i)]
    (V : StateSpace I A → StateSpace I A) (hV : Continuous V) (ν η : ℝ) :
    ∃ x : Strategy I A N, IsFeedbackEquilibrium V ν η x := by
  exact FeedbackExistence.continuous_evaluation_equilibrium (feedback V ν η)
    (feedback_continuous V hV ν η)

/-- The same equilibrium satisfies each finite-simplex variational inequality. -/
theorem feedback_equilibrium_VI {N : ℕ} [∀ i, Nonempty (A i)]
    {V : StateSpace I A → StateSpace I A} {ν η : ℝ} {x : Strategy I A N}
    (hx : IsFeedbackEquilibrium V ν η x) : ∀ c, VI (x.val c) (feedback V ν η x c) :=
  fun c => (supportMax_iff_VI (x.property c)).mp (hx c)

/-- The actual original action law: product randomization at a full type
profile, averaged under the fixed common prior. -/
def outcomeLaw {N : ℕ} (hN : 0 < N) (x : Strategy I A N) : ActionProfile I A → ℝ :=
  fun a => ∑ t : I → Types I A N,
    prior (I := I) (D := Coordinate I A) N hN t * ∏ i, x.val ⟨i, t i⟩ (a i)

theorem outcomeLaw_probability {N : ℕ} (hN : 0 < N) (x : Strategy I A N) :
    IsProbability (outcomeLaw hN x) := by
  change IsProbability (actionMeasure (prior (I := I) (D := Coordinate I A) N hN).mass
    (fun t : I → Types I A N => jointLaw (fun (i : I) (a : A i) => x.val ⟨i, t i⟩ a)))
  apply actionMeasure_isProbability
  · exact ⟨(commonPrior N hN).nonneg, (commonPrior N hN).finite_total⟩
  · intro t
    apply jointLaw_isProbability
    intro i
    exact x.property ⟨i, t i⟩

def outcomeDistribution {N : ℕ} (hN : 0 < N) (x : Strategy I A N) :
    DiscreteProb (ActionProfile I A) := ofFinite (outcomeLaw hN x) (outcomeLaw_probability hN x)

theorem outcomeLaw_continuous {N : ℕ} (hN : 0 < N) :
    Continuous (outcomeLaw (I := I) (A := A) hN) := by
  apply continuous_pi
  intro a
  unfold outcomeLaw
  apply continuous_finset_sum
  intro t _
  apply continuous_const.mul
  apply continuous_finset_prod
  intro i _
  exact strategy_coordinate_continuous ⟨i, t i⟩ (a i)

/-- Total variation between the actual laws is continuous in both strategies. -/
theorem outcomeLaw_tv_continuous {N : ℕ} (hN : 0 < N) :
    Continuous (fun p : Strategy I A N × Strategy I A N =>
      tv (outcomeLaw hN p.1) (outcomeLaw hN p.2)) := by
  unfold tv
  apply Continuous.div_const
  apply continuous_finset_sum
  intro a _
  exact (((continuous_apply a).comp ((outcomeLaw_continuous hN).comp continuous_fst)).sub
    ((continuous_apply a).comp ((outcomeLaw_continuous hN).comp continuous_snd))).abs

/-- The shared-path form of μ_N,x. The product is inside the noise expectation. -/
theorem outcomeLaw_eq_path_average {N : ℕ} (hN : 0 < N) (x : Strategy I A N)
    (a : ActionProfile I A) :
    outcomeLaw hN x a = ∑ ω : Path I A N, pathPrior N ω * ∏ i, dateBlock x ω i (a i) := by
  have h := prior_joint_action_identity (I := I) (D := Coordinate I A) hN
    (fun (i : I) (t : Types I A N) => x.val ⟨i, t⟩ (a i))
  change (∑ t : I → Types I A N, prior (I := I) (D := Coordinate I A) N hN t *
    ∏ i : I, x.val ⟨i, t i⟩ (a i)) = _
  apply h.trans
  apply Finset.sum_congr rfl
  intro ω _
  apply congrArg (fun r : ℝ => pathPrior N ω * r)
  apply Finset.prod_congr rfl
  intro i _
  rfl

/-- Agreement with the model's actual independent mixed actions and prior mixture. -/
theorem outcomeLaw_eq_model_mixture {N : ℕ} (hN : 0 < N) (x : Strategy I A N) :
    outcomeLaw hN x = (DiscreteProb.mixture (commonPrior N hN)
      (fun t => independentAction I A (fun i => ofFinite (x.val ⟨i, t i⟩) (x.property ⟨i, t i⟩)))).mass := by
  funext a
  exact (tsum_fintype _).symm

end KM.TimeAgentFeedback
