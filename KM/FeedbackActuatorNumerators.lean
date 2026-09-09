import KM.FeedbackActuatorIdealOutput
import KM.FeedbackMergedRawScores
import KM.ActualBaseNumerator
import KM.FeedbackActuatorBlockMass

/-! The concrete good/bad original payoff table for the actual finite
actuator family, and its uniform approximation to actual idealScores. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.FeedbackActuatorNumerators
open scoped BigOperators
open TimeAgentFeedback FeedbackActuatorFamily FeedbackActuatorMergedInputs FeedbackActuatorIdealOutput
variable {I : Type} [Fintype I] [Nontrivial I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Nontrivial (A i)] {N : ℕ}
local instance actualNumeratorsIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance actualNumeratorsPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Fixed before actuator accuracy or circuit parameters are chosen. -/
def payoffBound (g : BaseGame I A) (M : Agent I A N → ℝ) : ℝ :=
  (∑ i, ∑ a, |g i a|) + ∑ c, M c

theorem payoffBound_nonneg (g : BaseGame I A) (M : Agent I A N → ℝ)
    (hM : ∀ c, 0 ≤ M c) : 0 ≤ payoffBound g M := by
  unfold payoffBound
  exact add_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    (Finset.sum_nonneg (fun c _ => hM c))

theorem basePayoff_le (g : BaseGame I A) (M : Agent I A N → ℝ)
    (hM : ∀ c, 0 ≤ M c) (i : I) (a : ActionProfile I A) : |g i a| ≤ payoffBound g M := by
  have h1 : |g i a| ≤ ∑ a, |g i a| := Finset.single_le_sum
    (f := fun a => |g i a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 : (∑ a, |g i a|) ≤ ∑ j, ∑ a, |g j a| := Finset.single_le_sum
    (f := fun j => ∑ a, |g j a|) (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
  exact (h1.trans h2).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun c _ => hM c)))

theorem scale_le_payoffBound (g : BaseGame I A) (M : Agent I A N → ℝ)
    (hM : ∀ c, 0 ≤ M c) (c : Agent I A N) : M c ≤ payoffBound g M := by
  have h1 : M c ≤ ∑ d, M d := Finset.single_le_sum (f := M) (fun c _ => hM c) (Finset.mem_univ c)
  exact h1.trans (le_add_of_nonneg_left
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))))

variable (hN : 0 < N) (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
  (g : BaseGame I A) (M : Agent I A N → ℝ) (lam : ℝ) (hlam : 0 < lam)
  (P : ∀ k : Block S a₀, Parameters (A := A) (N := N) (agent S a₀ k).1)

local notation "Es" => components hN S a₀ high low lam hlam P
local notation "Os" => originals hN S a₀ high low lam hlam P
local notation "Out" => outputs hN S a₀ high low lam hlam P
local notation "Inj" => (fun k => originalType_injective hN S a₀ high low lam hlam k (P k))
local notation "Q" => mergeWeights hN S a₀ lam hlam P
local notation "Qpos" => mergeWeights_pos hN S a₀ lam hlam P
local notation "BlockV" => blockPayoff S a₀ high M

abbrev payoffTable : I → ActionProfile I A → MergedState hN S a₀ high low lam hlam P → ℝ :=
  FeedbackMergedPayoff.originalPayoff Es Os Out (fun _ => S) g BlockV

abbrev actualGame : Elaboration I A :=
  mergedGame hN S a₀ high low lam hlam P (payoffTable hN S a₀ high low g M lam hlam P)

abbrev actualOriginalStrategy (σ : (actualGame hN S a₀ high low g M lam hlam P).Strategy) :
    Strategy I A N := mergedOriginalStrategy hN S a₀ high low lam hlam P
      (payoffTable hN S a₀ high low g M lam hlam P) σ

theorem actual_good_normal (i : I) (t : Types I A N) (ht : t ∈ S) :
    (actualGame hN S a₀ high low g M lam hlam P).IsNormal g i (.inl t) :=
  FeedbackMergedPayoff.game_good_normal Es Os Out (fun _ => S) g BlockV Inj Q Qpos i t ht

theorem blockPayoff_uniform_bound (hM : ∀ c, 0 ≤ M c) (k : Block S a₀)
    (i : I) (a : ActionProfile I A) : |BlockV k i a| ≤ payoffBound g M :=
  (blockPayoff_bound S a₀ high M hM k i a).trans (scale_le_payoffBound g M hM _)

theorem output_recipient_iff (i : I) (t : Types I A N) (k : Block S a₀)
    (b : Fin (P k).labelCount) :
    FeedbackMergedPayoff.outputState Es Os Out ⟨k,b⟩ i = .inl t ↔
      k ∈ ownBlocks S a₀ ⟨i,t⟩ := by
  rw [FeedbackMergedPayoff.output_original_type_iff Es Os Out Inj,
    output_original_iff hN S a₀ high low lam hlam P, mem_ownBlocks]


variable (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
  (qtarget : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
  (σ : (actualGame hN S a₀ high low g M lam hlam P).Strategy)

local notation "X" => actualOriginalStrategy hN S a₀ high low g M lam hlam P σ
local notation "Target" => targetAtPlayer S a₀ high low r qtarget
local notation "Z" => mergedNormalizer hN S a₀ lam P
local notation "Theta" => rawWeights hN S a₀
local notation "W" => componentWeights hN S a₀ lam P
local notation "Wpos" => (fun k => normalizer_pos hN S a₀ lam hlam k (P k))

theorem baseNumerator_eq (i : I) (t : Types I A N) (a : A i) :
    FeedbackMergedPayoff.baseNumerator (commonPrior N hN)
      (FeedbackMergedPayoff.originalBehavior Es Os Out (fun _ => S) g BlockV Inj Q Qpos σ) g i t a =
      typeMarginal I (commonPrior N hN) i t * GoodTypeCorrection.evaluateBelief g i
        (TimeAgentPayoff.opponentBelief hN X i t) a :=
  FeedbackMergedPayoff.baseNumerator_actual_restriction hN g
    (actualGame hN S a₀ high low g M lam hlam P)
    (originalEmbedding hN S a₀ high low lam hlam P (payoffTable hN S a₀ high low g M lam hlam P))
    σ i t a

theorem scaled_ideal_eq_raw
    (hm : ∀ k, FeedbackOutputLaw.mass (Es k) (Out k) =
      (physicalMass hN S a₀ lam k / mixWeight S a₀ k) / W k)
    (i : I) (t : Types I A N) (a : A i) :
    Z * FeedbackMergedPayoff.idealOutput Es Out (fun _ => S) g BlockV Q i t a
      (ownBlocks S a₀ ⟨i,t⟩) (fun k => Target i k X) =
      rawIdealOutput hN S a₀ high low g M lam r qtarget X i t a := by
  have he := FeedbackMergedPayoff.scaled_idealOutput Es Out (fun _ => S) g BlockV
    Theta (mixWeight_pos hN S a₀) W Wpos (physicalMass hN S a₀ lam) hm
    i t a (ownBlocks S a₀ ⟨i,t⟩) (fun k => Target i k X)
  refine he.trans ?_
  unfold rawIdealOutput
  apply Finset.sum_congr (by ext; simp)
  intro k _
  simp only [mem_ownBlocks]
  by_cases hk : agent S a₀ k = ⟨i,t⟩
  · simp only [if_pos hk]
    congr 1
    apply Finset.sum_congr (by ext; simp)
    intro c _
    rfl
  · simp only [if_neg hk]

theorem selectedMass_bound
    (hm : ∀ k, FeedbackOutputLaw.mass (Es k) (Out k) =
      (physicalMass hN S a₀ lam k / mixWeight S a₀ k) / W k)
    (i : I) (t : Types I A N) :
    Z * FeedbackMergedPayoff.selectedOutputMass Es Out Q (ownBlocks S a₀ ⟨i,t⟩) ≤
      ∑ k, physicalMass hN S a₀ lam k := by
  have he := FeedbackMergedPayoff.scaled_selectedOutputMass Es Out Theta (mixWeight_pos hN S a₀)
    W Wpos (physicalMass hN S a₀ lam) hm (ownBlocks S a₀ ⟨i,t⟩)
  refine he.trans_le ?_
  apply Finset.sum_le_sum
  intro k _
  split_ifs
  · exact le_rfl
  · exact (physicalMass_pos hN S a₀ hlam k).le


local notation "MassPos" => FeedbackActuatorBlockMass.family_output_mass_pos hN S a₀ high low lam hlam P
local notation "MassEq" => FeedbackActuatorBlockMass.family_output_mass hN S a₀ high low lam hlam P
local notation "Restrict" => componentRestriction hN S a₀ high low lam hlam P
  (payoffTable hN S a₀ high low g M lam hlam P) σ

theorem residual_bound (τ : ℝ)
    (haux : (∑ k, mixWeight S a₀ k * auxMass S a₀ k (P k)) ≤ τ) :
    Z * FeedbackMergedPayoff.residualMass Es Os Out Q ≤ τ := by
  have he := FeedbackMergedPayoff.residualMass_of_raw Es Os Out Inj
    (outputs_injective hN S a₀ high low lam hlam P) (outputs_private hN S a₀ high low lam hlam P)
    Theta W Wpos (fun k => auxMass S a₀ k (P k))
    (FeedbackActuatorBlockMass.family_residual_mass hN S a₀ high low lam hlam P)
  change FeedbackMergedPayoff.residualMass Es Os Out Q =
    (∑ k, mixWeight S a₀ k * auxMass S a₀ k (P k)) / Z at he
  rw [he]
  have hZ := (mergedNormalizer_pos hN S a₀ lam hlam P).ne'
  have hc : Z * ((∑ k, mixWeight S a₀ k * auxMass S a₀ k (P k)) / Z) =
      ∑ k, mixWeight S a₀ k * auxMass S a₀ k (P k) := by field_simp
  rwa [hc]

theorem actual_tv_bound (α : ℝ)
    (htv : ∀ k, tv (outputLaw hN S a₀ high low lam hlam k (P k) (Restrict k))
      (target S a₀ high low r qtarget k X) ≤ α)
    (i : I) (t : Types I A N) (k : Block S a₀) (hk : k ∈ ownBlocks S a₀ ⟨i,t⟩) :
    tv (FeedbackOutputLaw.law (Es k) (Out k) (MassPos k)
      (FeedbackMergedPayoff.componentStrategy Es Os Out (fun _ => S) g BlockV Inj Q Qpos σ k) i)
      (Target i k X) ≤ α := by
  have hk' := (mem_ownBlocks S a₀ ⟨i,t⟩ k).mp hk
  have hi : (agent S a₀ k).1 = i := congrArg Sigma.fst hk'
  subst i
  change tv (fun a => FeedbackOutputLaw.law (Es k) (Out k) (MassPos k) (Restrict k)
      (agent S a₀ k).1 a) (Target (agent S a₀ k).1 k X) ≤ α
  rw [FeedbackActuatorBlockMass.family_actual_law_eq hN S a₀ high low lam hlam P k,
    targetAtPlayer_recipient]
  exact htv k


/-- Actual finite-family numerator approximation. The only approximation
input is the TV bound on its actual output laws, supplied simultaneously
for every BNE by the closed actuator-family construction. No numerator or
incentive approximation is assumed. The bound is uniform in type and action. -/
theorem actual_numerator_error (hhigh : ∀ i, high i ≠ low i) (hM : ∀ c, 0 ≤ M c)
    (Vfeedback : StateSpace I A → StateSpace I A) (ν η : ℝ)
    (hencode : ∀ c x a, 2*M c*(qtarget c x a-1/2) =
      feedback Vfeedback ν η x c a-feedback Vfeedback ν η x c (a₀ c.1))
    (α τ : ℝ) (hα : 0 ≤ α) (hτ : 0 ≤ τ)
    (haux : (∑ k, mixWeight S a₀ k * auxMass S a₀ k (P k)) ≤ τ)
    (htv : ∀ k, tv (outputLaw hN S a₀ high low lam hlam k (P k) (Restrict k))
      (target S a₀ high low r qtarget k X) ≤ α)
    (i : I) (t : Types I A N) (a : A i) :
    |Z * (actualGame hN S a₀ high low g M lam hlam P).expectedPayoffNumerator σ i (.inl t) a -
      FeedbackIdealScores.idealScores hN g Vfeedback ν η S lam r a₀ X ⟨i,t⟩ a| ≤
        payoffBound g M * (τ + 2 * (∑ k, physicalMass hN S a₀ lam k) * α) := by
  have hZ := mergedNormalizer_pos hN S a₀ lam hlam P
  have hG := payoffBound_nonneg g M hM
  have hOut := outputs_injective hN S a₀ high low lam hlam P
  have hPrivate := outputs_private hN S a₀ high low lam hlam P
  have hInc := output_recipient_iff hN S a₀ high low lam hlam P i t
  have hTV := actual_tv_bound hN S a₀ high low g M lam hlam P r qtarget σ α htv i t
  have hResidual := residual_bound hN S a₀ high low lam hlam P τ haux
  have hMass := selectedMass_bound hN S a₀ high low lam hlam P MassEq i t
  have hRaw := scaled_ideal_eq_raw hN S a₀ high low g M lam hlam P r qtarget σ MassEq i t a
  have hIdeal := rawIdealOutput_with_original_eq_idealScores hN S a₀ high low hhigh
    g M lam Vfeedback ν η r qtarget hencode X i t a
  by_cases ht : t ∈ S
  · have hp : ∀ p, FiniteComponentMerge.prior Es Os Q (FiniteComponentMerge.originalState Es Os p) =
        commonPrior N hN p / Z := fun p => merged_original_prior hN S a₀ high low lam hlam P
          (payoffTable hN S a₀ high low g M lam hlam P) p
    have he := FeedbackMergedPayoff.raw_good_numerator_error Es Os Out (fun _ => S) g BlockV
      Inj Q Qpos σ hOut hPrivate MassPos (commonPrior N hN) Z hZ hp
      i t ht a (ownBlocks S a₀ ⟨i,t⟩) hInc (fun k => Target i k X)
      (payoffBound g M) α τ (∑ k, physicalMass hN S a₀ lam k) hG hα
      (basePayoff_le g M hM i) hTV hResidual hMass
    rw [baseNumerator_eq hN S a₀ high low g M lam hlam P σ i t a,hRaw] at he
    rw [if_pos ht] at hIdeal
    rwa [hIdeal] at he
  · have he := FeedbackMergedPayoff.raw_bad_numerator_error Es Os Out (fun _ => S) g BlockV
      Inj Q Qpos σ hOut hPrivate MassPos Z hZ.le
      i t ht a (ownBlocks S a₀ ⟨i,t⟩) hInc (fun k => Target i k X)
      (payoffBound g M) α (∑ k, physicalMass hN S a₀ lam k) hG hα
      (fun k c => blockPayoff_uniform_bound S a₀ high g M hM k i ((Es k).insertAction i a c)) hTV hMass
    rw [hRaw] at he
    rw [if_neg ht,zero_add] at hIdeal
    rw [hIdeal] at he
    refine he.trans ?_
    nlinarith [mul_nonneg hG hτ]

end KM.FeedbackActuatorNumerators
