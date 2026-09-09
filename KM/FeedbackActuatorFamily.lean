import KM.FeedbackIdealScores
import KM.ProbeStrategyCoordinates
import KM.BadTypeBlocks
import KM.QuantileActuatorRealization
import KM.QuantileActuatorInterfaces
import KM.RealizationMassAccounting

/-! The finite family of actual actuator blocks for the fixed time-agent
problem. Good types have one correlated-belief block; bad types have one
binary block for each non-reference action. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace KM.FeedbackActuatorFamily
open TimeAgentFeedback
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {N : ℕ}
local instance feedbackFamilyIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance feedbackFamilyPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance feedbackFamilyOpponentDecidableEq (R : I) :
    DecidableEq (QuantileExtension.Opponent R) := fun a b => Classical.propDecidable (a=b)

abbrev GoodBlock (S : Set (Types I A N)) := {c : Agent I A N // c.2 ∈ S}
abbrev BadBlock (S : Set (Types I A N)) (a₀ : ∀ i, A i) :=
  Σ c : {c : Agent I A N // c.2 ∉ S}, {a : A c.val.1 // a ≠ a₀ c.val.1}
abbrev Block (S : Set (Types I A N)) (a₀ : ∀ i, A i) := GoodBlock S ⊕ BadBlock S a₀

def agent (S : Set (Types I A N)) (a₀ : ∀ i, A i) : Block S a₀ → Agent I A N
  | .inl c => c.val
  | .inr c => c.1.val

theorem block_nonempty [Nonempty I] [∀ i, Nontrivial (A i)] (hN : 0 < N)
    (S : Set (Types I A N)) (a₀ : ∀ i, A i) : Nonempty (Block S a₀) := by
  let i : I := Classical.choice inferInstance
  let t : Types I A N := NoisePrior.observe (fun _ _ => false) ⟨0,hN⟩
  by_cases ht : t ∈ S
  · exact ⟨.inl ⟨⟨i,t⟩,ht⟩⟩
  · obtain ⟨a,ha⟩ := exists_ne (a₀ i)
    exact ⟨.inr ⟨⟨⟨i,t⟩,ht⟩,a,ha⟩⟩

def mixWeight (S : Set (Types I A N)) (a₀ : ∀ i, A i) : Block S a₀ → ℝ :=
  NoisePrior.uniformWeight (Block S a₀)

theorem mixWeight_probability [Nonempty I] [∀ i, Nontrivial (A i)] (hN : 0 < N)
    (S : Set (Types I A N)) (a₀ : ∀ i, A i) : IsProbability (mixWeight S a₀) :=
  NoisePrior.uniformWeight_probability _ (block_nonempty hN S a₀)

theorem mixWeight_pos [Nonempty I] [∀ i, Nontrivial (A i)] (hN : 0 < N)
    (S : Set (Types I A N)) (a₀ : ∀ i, A i) (k : Block S a₀) : 0 < mixWeight S a₀ k :=
  NoisePrior.uniformWeight_positive _ (block_nonempty hN S a₀) k

def mixPrior [Nonempty I] [∀ i, Nontrivial (A i)] (hN : 0 < N)
    (S : Set (Types I A N)) (a₀ : ∀ i, A i) : DiscreteProb (Block S a₀) :=
  NoisePrior.ofFinite (mixWeight S a₀) (mixWeight_probability hN S a₀)

def physicalMass (hN : 0 < N) (S : Set (Types I A N)) (a₀ : ∀ i, A i)
    (lam : ℝ) : Block S a₀ → ℝ
  | .inl c => lam * typeMarginal I (commonPrior N hN) c.val.1 c.val.2
  | .inr c => typeMarginal I (commonPrior N hN) c.1.val.1 c.1.val.2

theorem physicalMass_pos (hN : 0 < N) (S : Set (Types I A N)) (a₀ : ∀ i, A i)
    {lam : ℝ} (hlam : 0 < lam) (k : Block S a₀) : 0 < physicalMass hN S a₀ lam k := by
  cases k with
  | inl c => exact mul_pos hlam (commonPrior_positive_marginal hN c.val.1 c.val.2)
  | inr c => exact commonPrior_positive_marginal hN c.1.val.1 c.1.val.2

/-- Full profiles, shared by all opponents at one output label. -/
def highProfile (high : ∀ i, A i) (R : I) : OpponentProfile A R := fun j => high j
def lowProfile (low : ∀ i, A i) (R : I) : OpponentProfile A R := fun j => low j

def target (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (k : Block S a₀) (x : Strategy I A N) : OpponentProfile A (agent S a₀ k).1 → ℝ :=
  match k with
  | .inl c => r c.val x
  | .inr c => BadTypeBlocks.binaryTarget (highProfile high c.1.val.1)
      (lowProfile low c.1.val.1) (q c.1.val x c.2.val)

theorem target_probability (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (hr : ∀ c x, IsProbability (r c x)) (hq : ∀ c x a, 0 < q c x a ∧ q c x a < 1)
    (k : Block S a₀) (x : Strategy I A N) : IsProbability (target S a₀ high low r q k x) := by
  cases k with
  | inl c => exact hr c.val x
  | inr c =>
      exact BadTypeBlocks.binaryTarget_probability _ _
        (hq c.1.val x c.2.val).1.le (hq c.1.val x c.2.val).2.le

theorem target_continuous (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (hr : ∀ c, Continuous (r c)) (hq : ∀ c a, Continuous (fun x => q c x a))
    (k : Block S a₀) : Continuous (target S a₀ high low r q k) := by
  cases k with
  | inl c => exact hr c.val
  | inr c => exact continuous_pi (fun b => BadTypeBlocks.binaryTarget_coordinate_continuous
      _ _ _ (hq c.1.val c.2.val) b)

def circuitTarget (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (hr : ∀ c, Continuous (r c)) (hq : ∀ c a, Continuous (fun x => q c x a))
    (k : Block S a₀) :
    C(ProbeNetwork.strategyDomain (fun _ : I => Types I A N) A (agent S a₀ k).1,
      OpponentProfile A (agent S a₀ k).1 → ℝ) :=
  ⟨fun z => target S a₀ high low r q k (ProbeStrategyCoordinates.strategyOfPoint _ z),
    (target_continuous S a₀ high low r q hr hq k).comp
      (ProbeStrategyCoordinates.strategyOfPoint_continuous _)⟩

/-- The auxiliary host is another existing player; no strategic player is added. -/
def otherPlayer [Nontrivial I] (R : I) : I := Classical.choose (exists_ne R)
theorem otherPlayer_ne [Nontrivial I] (R : I) : R ≠ otherPlayer R :=
  Ne.symm (Classical.choose_spec (exists_ne R))

def cutCount (R : I) : ℕ := Fintype.card (OpponentProfile A R)-1

def profiles [∀ i, Nonempty (A i)] (R : I) :
    Fin (cutCount (A := A) R+1) ≃ OpponentProfile A R := by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin]
  apply Nat.sub_add_cancel
  exact Fintype.card_pos_iff.mpr inferInstance

def originalMarginals (hN : 0 < N) :
    ManyGateNetwork.PositiveOriginalMarginals (commonPrior (I := I) (A := A) N hN) :=
  (ManyGateNetwork.positiveOriginalMarginals_iff _).mpr (commonPrior_positive_marginal hN)

/-- Only circuit/state parameters are stored. No equilibrium, approximation,
normality, or implementation theorem is placed into a field. -/
structure Parameters (R : I) where
  expr : Fin (cutCount (A := A) R) → Circuit.Expr
    (ProbeNetwork.Coordinate (fun _ : I => Types I A N) A R)
  probeCount : ℕ
  probe_pos : 0 < probeCount
  labelCount : ℕ
  label_pos : 0 < labelCount
  internalMass : ℝ
  internal_pos : 0 < internalMass

def component [Nontrivial I] [∀ i, Nontrivial (A i)]
    (hN : 0 < N) (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
    (lam : ℝ) (hlam : 0 < lam) (k : Block S a₀) (P : Parameters (A := A) (N := N) (agent S a₀ k).1) :
    Elaboration I A :=
  QuantileActuator.game (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 P.expr P.probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ P.internalMass P.internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) P.label_pos

section Components
variable [Nontrivial I] [∀ i, Nontrivial (A i)]
variable (hN : 0 < N) (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
  (lam : ℝ) (hlam : 0 < lam) (k : Block S a₀)
  (P : Parameters (A := A) (N := N) (agent S a₀ k).1)

def originalType (i : I) (t : Types I A N) :
    (component hN S a₀ high low lam hlam k P).Types i :=
  QuantileActuator.originalType (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 P.expr P.probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ P.internalMass P.internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) P.label_pos i t

def outputState (m : Fin P.labelCount) :
    (component hN S a₀ high low lam hlam k P).State :=
  QuantileActuator.outputState (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 P.expr P.probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ P.internalMass P.internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) P.label_pos m

def outputLaw (σ : (component hN S a₀ high low lam hlam k P).Strategy) :
    OpponentProfile A (agent S a₀ k).1 → ℝ :=
  QuantileActuator.outputLaw (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 P.expr P.probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ P.internalMass P.internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) P.label_pos σ

def originalStrategy (σ : (component hN S a₀ high low lam hlam k P).Strategy) : Strategy I A N :=
  FeedbackImplementation.originalRestriction _ (originalType hN S a₀ high low lam hlam k P) σ

def auxMass : ℝ := (QuantileActuator.auxiliaryCount
    (fun _ : I => Types I A N) A (agent S a₀ k).1 P.expr P.probeCount P.labelCount : ℝ)*P.internalMass

def normalizer : ℝ := QuantileActuator.fullWeight (agent S a₀ k).1
  P.expr P.probeCount P.internalMass (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
  (Θ := P.labelCount)

instance component_types_fintype (i : I) :
    Fintype ((component hN S a₀ high low lam hlam k P).Types i) := by
  unfold component
  infer_instance

theorem component_finite : (component hN S a₀ high low lam hlam k P).IsFinite :=
  fun _ => inferInstance

theorem originalType_injective (i : I) :
    Function.Injective (originalType hN S a₀ high low lam hlam k P i) := by
  unfold originalType
  exact QuantileActuator.originalType_injective (commonPrior N hN) (originalMarginals hN)
    (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
    (agent S a₀ k).2 P.expr P.probeCount
    (high (agent S a₀ k).1) (low (agent S a₀ k).1)
    (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
    a₀ P.internalMass P.internal_pos 0 (profiles (agent S a₀ k).1)
    (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
    (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) P.label_pos i

theorem original_normal (i : I) (t : Types I A N) :
    (component hN S a₀ high low lam hlam k P).IsNormal 0 i
      (originalType hN S a₀ high low lam hlam k P i t) := by
  apply QuantileActuator.original_normal
  · exact div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)
  · exact P.label_pos

theorem original_prior (t : I → Types I A N) :
    (component hN S a₀ high low lam hlam k P).prior
      (fun i => originalType hN S a₀ high low lam hlam k P i (t i)) =
      commonPrior N hN t / normalizer hN S a₀ lam k P := by
  apply QuantileActuator.original_prior
  · exact div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)
  · exact P.label_pos

theorem output_prior (m : Fin P.labelCount) :
    (component hN S a₀ high low lam hlam k P).prior
      (outputState hN S a₀ high low lam hlam k P m) =
      ((physicalMass hN S a₀ lam k / mixWeight S a₀ k) / P.labelCount) /
        normalizer hN S a₀ lam k P := by
  apply QuantileActuator.output_prior
  · exact div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)
  · exact P.label_pos

theorem normalizer_eq : normalizer hN S a₀ lam k P =
    1+auxMass S a₀ k P+physicalMass hN S a₀ lam k / mixWeight S a₀ k := by
  apply QuantileActuator.fullWeight_eq _ _ _ _ P.internal_pos _ P.label_pos

include hlam in
theorem normalizer_pos : 0 < normalizer hN S a₀ lam k P := by
  rw [normalizer_eq hN S a₀ lam k P]
  have ha : 0 ≤ auxMass S a₀ k P :=
    mul_nonneg (Nat.cast_nonneg _) P.internal_pos.le
  have hp := physicalMass_pos hN S a₀ hlam k
  have hw := mixWeight_pos hN S a₀ k
  positivity

theorem circuitPoint_is_originalStrategy
    (σ : (component hN S a₀ high low lam hlam k P).Strategy) :
    ProbeStrategyCoordinates.strategyOfPoint (agent S a₀ k).1
      (QuantileActuator.originalPoint (commonPrior N hN) (originalMarginals hN)
        (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
        (agent S a₀ k).2 P.expr P.probeCount
        (high (agent S a₀ k).1) (low (agent S a₀ k).1)
        (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
        a₀ P.internalMass P.internal_pos 0 (profiles (agent S a₀ k).1)
        (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
        (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k)) P.label_pos σ) =
      originalStrategy hN S a₀ high low lam hlam k P σ := by
  apply ProbeStrategyCoordinates.strategyOfPoint_originalRestriction
  · exact fun t a => rfl
  · exact fun s a => rfl

end Components

/-- All component circuits and finite state spaces are selected together,
before any equilibrium is chosen. Their all-BNE approximation is uniform
over the full original strategy, including the recipient's own coordinates. -/
theorem exists_component_family [Nontrivial I] [∀ i, Nontrivial (A i)]
    (hN : 0 < N) (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
    (hhigh : ∀ i, high i ≠ low i) (lam : ℝ) (hlam : 0 < lam)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (hrcont : ∀ c, Continuous (r c)) (hrprob : ∀ c x, IsProbability (r c x))
    (hqcont : ∀ c a, Continuous (fun x => q c x a))
    (hqprob : ∀ c x a, 0 < q c x a ∧ q c x a < 1)
    {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    ∃ P : ∀ k : Block S a₀, Parameters (A := A) (N := N) (agent S a₀ k).1,
      (∀ k, auxMass S a₀ k (P k) < τ) ∧
      (∀ k σ, (component hN S a₀ high low lam hlam k (P k)).IsBNE σ →
        tv (outputLaw hN S a₀ high low lam hlam k (P k) σ)
          (target S a₀ high low r q k
            (originalStrategy hN S a₀ high low lam hlam k (P k) σ)) < α) := by
  have hex (k : Block S a₀) :
      ∃ P : Parameters (A := A) (N := N) (agent S a₀ k).1,
        auxMass S a₀ k P < τ ∧
        ∀ σ, (component hN S a₀ high low lam hlam k P).IsBNE σ →
          tv (outputLaw hN S a₀ high low lam hlam k P σ)
            (target S a₀ high low r q k
              (originalStrategy hN S a₀ high low lam hlam k P σ)) < α := by
    have ht (z : ProbeNetwork.strategyDomain (fun _ : I => Types I A N) A (agent S a₀ k).1) :
        IsProbability (circuitTarget S a₀ high low r q hrcont hqcont k z) :=
      target_probability S a₀ high low r q hrprob hqprob k _
    obtain ⟨γ,hγ,e,Q,hQ,Θ,hΘ,ρ,hρ,haux,_hprec,_hfin,_hinj,_hnorm,_hprior,
      _hw,_hout,_hne,happrox⟩ :=
      QuantileActuator.exists_uniform_actuator (commonPrior N hN) (originalMarginals hN)
        (agent S a₀ k).1 (otherPlayer (agent S a₀ k).1) (otherPlayer_ne _)
        (agent S a₀ k).2 0
        (high (agent S a₀ k).1) (low (agent S a₀ k).1)
        (high (otherPlayer (agent S a₀ k).1)) (low (otherPlayer (agent S a₀ k).1))
        a₀ (profiles (agent S a₀ k).1)
        (physicalMass hN S a₀ lam k / mixWeight S a₀ k)
        (div_pos (physicalMass_pos hN S a₀ hlam k) (mixWeight_pos hN S a₀ k))
        (hhigh _) (hhigh _) (circuitTarget S a₀ high low r q hrcont hqcont k) ht hα hτ
    let P : Parameters (A := A) (N := N) (agent S a₀ k).1 := ⟨e,Q,hQ,Θ,hΘ,ρ,hρ⟩
    refine ⟨P,haux,?_⟩
    intro σ hσ
    have hh := happrox σ hσ
    change tv (outputLaw hN S a₀ high low lam hlam k P σ)
      (target S a₀ high low r q k _) < α at hh
    rw [circuitPoint_is_originalStrategy hN S a₀ high low lam hlam k P σ] at hh
    exact hh
  choose P hp ha using hex
  exact ⟨P,hp,ha⟩

/-- The merge's physical auxiliary mass is the θ-weighted sum of component
raw auxiliary masses. Thus the preceding common component tolerance gives
the requested total tolerance; no bound on the whole payoff family is used. -/
theorem weighted_auxMass_lt [Nontrivial I] [∀ i, Nontrivial (A i)]
    (hN : 0 < N) (S : Set (Types I A N)) (a₀ : ∀ i, A i)
    (P : ∀ k : Block S a₀, Parameters (A := A) (N := N) (agent S a₀ k).1)
    {τ : ℝ} (hP : ∀ k, auxMass S a₀ k (P k) < τ) :
    (∑ k, mixWeight S a₀ k * auxMass S a₀ k (P k)) < τ := by
  have hlt : (∑ k, mixWeight S a₀ k * auxMass S a₀ k (P k)) <
      ∑ k, mixWeight S a₀ k * τ := by
    apply Finset.sum_lt_sum
    · intro k _
      exact (mul_lt_mul_of_pos_left (hP k) (mixWeight_pos hN S a₀ k)).le
    · obtain ⟨k⟩ := block_nonempty hN S a₀
      exact ⟨k,Finset.mem_univ _,mul_lt_mul_of_pos_left (hP k) (mixWeight_pos hN S a₀ k)⟩
  simpa only [← Finset.sum_mul, (mixWeight_probability hN S a₀).2, one_mul] using hlt

private theorem sum_subtype_ite {B : Type*} [Fintype B] (p : B → Prop)
    [Fintype {b // p b}] (f : B → ℝ) :
    (∑ b : {b // p b}, f b) = ∑ b, if p b then f b else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f, Finset.sum_filter]

/-- Exact equality with the Stage 4 mass expression: one λP block per good
type and exactly |A_i|−1 blocks of mass P for each bad type. -/
theorem sum_physicalMass [∀ i, Nonempty (A i)] (hN : 0 < N)
    (S : Set (Types I A N)) (a₀ : ∀ i, A i) (lam : ℝ) :
    (∑ k : Block S a₀, physicalMass hN S a₀ lam k) =
      RealizationMassAccounting.outputMass (commonPrior N hN) (fun _ => S)
        (fun i => Fintype.card (A i)) lam := by
  have hcard (i : I) : (Fintype.card {a : A i // a ≠ a₀ i} : ℝ) =
      (Fintype.card (A i) : ℝ)-1 := by
    rw [Fintype.card_subtype_compl (fun a : A i => a=a₀ i)]
    simp only [Fintype.card_unique]
    rw [Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance), Nat.cast_one]
  rw [Fintype.sum_sum_type]
  change (∑ c : GoodBlock S, lam*typeMarginal I (commonPrior N hN) c.val.1 c.val.2) +
    (∑ c : BadBlock S a₀, typeMarginal I (commonPrior N hN) c.1.val.1 c.1.val.2) = _
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  rw [sum_subtype_ite (fun c : Agent I A N => c.2 ∈ S)
      (fun c => lam*typeMarginal I (commonPrior N hN) c.1 c.2),
    sum_subtype_ite (fun c : Agent I A N => c.2 ∉ S)
      (fun c => ((Fintype.card (A c.1) : ℝ)-1)*typeMarginal I (commonPrior N hN) c.1 c.2),
    Fintype.sum_sigma, Fintype.sum_sigma,
    ← Finset.sum_add_distrib]
  unfold RealizationMassAccounting.outputMass
  apply Finset.sum_congr rfl
  intro i _
  congr 1 <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;>
    intro t _ <;> split_ifs <;> simp

#print axioms block_nonempty
#print axioms target_continuous
#print axioms target_probability
#print axioms exists_component_family
#print axioms circuitPoint_is_originalStrategy
#print axioms weighted_auxMass_lt
#print axioms sum_physicalMass
end KM.FeedbackActuatorFamily
