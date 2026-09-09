import KM.FeedbackActuatorMergedInputs
import KM.FeedbackMergedOutputError

/-! Actual finite block indexing and the ideal expectation of its literal
original payoff table. The resulting raw output sum is exactly the good
belief-correction term or the bad reference-shifted feedback vector. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace KM.FeedbackActuatorIdealOutput
open scoped BigOperators
open TimeAgentFeedback FeedbackActuatorFamily GoodTypeCorrection
variable {I : Type} [Fintype I] [Nontrivial I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Nontrivial (A i)] {N : ℕ}
local instance feedbackIdealOutputIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance feedbackIdealOutputPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance feedbackIdealOutputOpponentDecidableEq (R : I) :
    DecidableEq (QuantileExtension.Opponent R) := fun a b => Classical.propDecidable (a=b)

def ownBlocks (S : Set (Types I A N)) (a₀ : ∀ i, A i) (c : Agent I A N) :
    Finset (Block S a₀) := Finset.univ.filter (fun k => agent S a₀ k=c)

@[simp] theorem mem_ownBlocks (S : Set (Types I A N)) (a₀ : ∀ i, A i)
    (c : Agent I A N) (k : Block S a₀) : k ∈ ownBlocks S a₀ c ↔ agent S a₀ k=c := by
  simp [ownBlocks]

theorem sum_good_blocks (S : Set (Types I A N)) (a₀ : ∀ i, A i)
    (c : Agent I A N) (hc : c.2 ∈ S) (f : Block S a₀ → ℝ) :
    (∑ k, if agent S a₀ k=c then f k else 0) = f (.inl ⟨c,hc⟩) := by
  rw [Finset.sum_eq_single (.inl ⟨c,hc⟩)]
  · simp [agent]
  · intro k _ hk
    apply if_neg
    intro he
    cases k with
    | inl k => exact hk (congrArg Sum.inl (Subtype.ext he))
    | inr k =>
        apply k.1.property
        change k.1.val=c at he
        exact he.symm ▸ hc
  · simp

theorem sum_bad_blocks (S : Set (Types I A N)) (a₀ : ∀ i, A i)
    (c : Agent I A N) (hc : c.2 ∉ S) (f : Block S a₀ → ℝ) :
    (∑ k, if agent S a₀ k=c then f k else 0) =
      ∑ a : {a : A c.1 // a ≠ a₀ c.1}, f (.inr ⟨⟨c,hc⟩,a⟩) := by
  rw [Fintype.sum_sum_type]
  have hg : (∑ k : GoodBlock S, if agent S a₀ (.inl k)=c then f (.inl k) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro k _
    apply if_neg
    intro he
    exact hc (he ▸ k.property)
  rw [hg,zero_add,Fintype.sum_sigma,Finset.sum_eq_single (⟨c,hc⟩ : {c : Agent I A N // c.2 ∉ S})]
  · simp [agent]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro a _
    exact if_neg (fun he => hk (Subtype.ext he))
  · simp

def blockPayoff (S : Set (Types I A N)) (a₀ high : ∀ i, A i)
    (M : Agent I A N → ℝ) : Block S a₀ → I → ActionProfile I A → ℝ
  | .inl _, _, _ => 0
  | .inr k, i, a => FeedbackMergedPayoff.badBlockPayoff k.1.val.1
      (otherPlayer k.1.val.1) (M k.1.val) (high (otherPlayer k.1.val.1)) k.2.val i a

/-- Extend by zero at unrelated recipient players only to give all blocks
the same target type when forming a fixed recipient's finite sum. -/
def targetAtPlayer (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (i : I) (k : Block S a₀) (x : Strategy I A N) : OpponentProfile A i → ℝ :=
  if h : (agent S a₀ k).1=i then h ▸ target S a₀ high low r q k x else 0

def effectivePayoff (S : Set (Types I A N)) (a₀ high : ∀ i, A i)
    (g : BaseGame I A) (M : Agent I A N → ℝ)
    (k : Block S a₀) (i : I) (t : Types I A N) (a : A i) (b : OpponentProfile A i) : ℝ :=
  if t ∈ S then g i (combineAction i a b) else
    blockPayoff S a₀ high M k i (combineAction i a b)

def rawIdealOutput (hN : 0 < N) (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
    (g : BaseGame I A) (M : Agent I A N → ℝ) (lam : ℝ)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (x : Strategy I A N) (i : I) (t : Types I A N) (a : A i) : ℝ :=
  ∑ k, if agent S a₀ k=⟨i,t⟩ then physicalMass hN S a₀ lam k *
    ∑ b, targetAtPlayer S a₀ high low r q i k x b * effectivePayoff S a₀ high g M k i t a b
      else 0

theorem rawIdealOutput_good (hN : 0 < N) (S : Set (Types I A N))
    (a₀ high low : ∀ i, A i) (g : BaseGame I A) (M : Agent I A N → ℝ) (lam : ℝ)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (x : Strategy I A N) (i : I) (t : Types I A N) (ht : t ∈ S) (a : A i) :
    rawIdealOutput hN S a₀ high low g M lam r q x i t a =
      lam * typeMarginal I (commonPrior N hN) i t * evaluateBelief g i (r ⟨i,t⟩ x) a := by
  rw [rawIdealOutput,sum_good_blocks S a₀ ⟨i,t⟩ ht]
  simp only [physicalMass,targetAtPlayer,agent,dite_true,target,effectivePayoff,if_pos ht,
    evaluateBelief]
  congr 1
  apply Finset.sum_congr
  · ext b; simp
  · intro b _
    exact mul_comm _ _

theorem binary_target_payoff (high low : ∀ i, A i) (hhigh : ∀ i, high i ≠ low i)
    (i : I) (a b : A i) (q M : ℝ) :
    (∑ c, BadTypeBlocks.binaryTarget (highProfile high i) (lowProfile low i) q c *
      FeedbackMergedPayoff.badBlockPayoff i (otherPlayer i) M (high (otherPlayer i)) b
        i (combineAction i a c)) = if a=b then 2*M*(q-1/2) else 0 := by
  rw [BadTypeBlocks.binaryTarget_mean]
  have hother : otherPlayer i ≠ i := Ne.symm (otherPlayer_ne i)
  by_cases hab : a=b
  · simp [FeedbackMergedPayoff.badBlockPayoff,combineAction,highProfile,lowProfile,
      hother,hab,Ne.symm (hhigh (otherPlayer i))]
    ring
  · simp [FeedbackMergedPayoff.badBlockPayoff,combineAction,hab]

theorem rawIdealOutput_bad (hN : 0 < N) (S : Set (Types I A N))
    (a₀ high low : ∀ i, A i) (hhigh : ∀ i, high i ≠ low i)
    (g : BaseGame I A) (M : Agent I A N → ℝ) (lam : ℝ)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (w : Strategy I A N → ∀ c : Agent I A N, A c.1 → ℝ)
    (hq : ∀ c x a, 2*M c*(q c x a-1/2)=w x c a-w x c (a₀ c.1))
    (x : Strategy I A N) (i : I) (t : Types I A N) (ht : t ∉ S) (a : A i) :
    rawIdealOutput hN S a₀ high low g M lam r q x i t a =
      typeMarginal I (commonPrior N hN) i t * (w x ⟨i,t⟩ a-w x ⟨i,t⟩ (a₀ i)) := by
  rw [rawIdealOutput,sum_bad_blocks S a₀ ⟨i,t⟩ ht]
  simp only [physicalMass,targetAtPlayer,agent,dite_true,target,effectivePayoff,if_neg ht,blockPayoff]
  simp_rw [binary_target_payoff high low hhigh, hq, mul_ite, mul_zero]
  rw [← Finset.sum_subtype (Finset.univ.erase (a₀ i)) (by simp)
    (fun b => if a=b then typeMarginal I (commonPrior N hN) i t *
      (w x ⟨i,t⟩ b-w x ⟨i,t⟩ (a₀ i)) else 0)]
  exact BadTypeBlocks.sum_nonreference_blocks (a₀ i) a (w x ⟨i,t⟩)
    (typeMarginal I (commonPrior N hN) i t)

theorem targetAtPlayer_recipient (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (k : Block S a₀) (x : Strategy I A N) :
    targetAtPlayer S a₀ high low r q (agent S a₀ k).1 k x = target S a₀ high low r q k x := by
  simp only [targetAtPlayer,dite_true]

theorem blockPayoff_bound (S : Set (Types I A N)) (a₀ high : ∀ i, A i)
    (M : Agent I A N → ℝ) (hM : ∀ c, 0 ≤ M c) (k : Block S a₀)
    (i : I) (a : ActionProfile I A) :
    |blockPayoff S a₀ high M k i a| ≤ M (agent S a₀ k) := by
  cases k with
  | inl c => simpa only [blockPayoff,agent,abs_zero] using hM c.val
  | inr k =>
      simp only [blockPayoff,FeedbackMergedPayoff.badBlockPayoff]
      split_ifs <;> have h := hM k.1.val
      all_goals dsimp only [agent]
      all_goals rw [abs_le] <;> constructor <;> nlinarith

/-- A bound only for original-type payoff tables, fixed from g and M before
choosing the actuator circuits or their precision. Helper payoffs are not
asserted uniformly bounded across the resulting elaboration family. -/
theorem exists_original_payoff_bound (S : Set (Types I A N)) (a₀ high : ∀ i, A i)
    (g : BaseGame I A) (M : Agent I A N → ℝ) (hM : ∀ c, 0 ≤ M c) :
    ∃ G : ℝ, 0 < G ∧ (∀ i a, |g i a| ≤ G) ∧
      (∀ k i a, |blockPayoff S a₀ high M k i a| ≤ G) := by
  let G := ‖g‖+‖M‖+1
  have hG : 0 < G := by dsimp only [G]; positivity
  refine ⟨G,hG,?_,?_⟩
  · intro i a
    have hg1 : |g i a| ≤ ‖g i‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (g i) a
    have hga : |g i a| ≤ ‖g‖ := hg1.trans (norm_le_pi_norm g i)
    exact hga.trans (by dsimp only [G]; linarith [norm_nonneg M])
  · intro k i a
    have hmb : M (agent S a₀ k) ≤ ‖M‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm M (agent S a₀ k))
    exact (blockPayoff_bound S a₀ high M hM k i a).trans
      (hmb.trans (by dsimp only [G]; linarith [norm_nonneg g]))

theorem selected_physicalMass_good (hN : 0 < N) (S : Set (Types I A N))
    (a₀ : ∀ i, A i) (lam : ℝ) (i : I) (t : Types I A N) (ht : t ∈ S) :
    (∑ k, if k ∈ ownBlocks S a₀ ⟨i,t⟩ then physicalMass hN S a₀ lam k else 0) =
      lam*typeMarginal I (commonPrior N hN) i t := by
  simp_rw [mem_ownBlocks]
  exact sum_good_blocks S a₀ ⟨i,t⟩ ht (physicalMass hN S a₀ lam)

theorem selected_physicalMass_bad (hN : 0 < N) (S : Set (Types I A N))
    (a₀ : ∀ i, A i) (lam : ℝ) (i : I) (t : Types I A N) (ht : t ∉ S) :
    (∑ k, if k ∈ ownBlocks S a₀ ⟨i,t⟩ then physicalMass hN S a₀ lam k else 0) =
      ((Fintype.card (A i) : ℝ)-1)*typeMarginal I (commonPrior N hN) i t := by
  simp_rw [mem_ownBlocks]
  rw [sum_bad_blocks S a₀ ⟨i,t⟩ ht]
  simp only [physicalMass,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  congr 1
  rw [Fintype.card_subtype_compl (fun a : A i => a=a₀ i)]
  simp only [Fintype.card_unique]
  rw [Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance),Nat.cast_one]

/-- Adding the original-state numerator at good types produces exactly the
previously constructed ideal score, including the reference action at bad types. -/
theorem rawIdealOutput_with_original_eq_idealScores (hN : 0 < N)
    (S : Set (Types I A N)) (a₀ high low : ∀ i, A i) (hhigh : ∀ i, high i ≠ low i)
    (g : BaseGame I A) (M : Agent I A N → ℝ) (lam : ℝ)
    (V : StateSpace I A → StateSpace I A) (ν η : ℝ)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (hq : ∀ c x a, 2*M c*(q c x a-1/2)=feedback V ν η x c a-feedback V ν η x c (a₀ c.1))
    (x : Strategy I A N) (i : I) (t : Types I A N) (a : A i) :
    (if t ∈ S then typeMarginal I (commonPrior N hN) i t *
      evaluateBelief g i (TimeAgentPayoff.opponentBelief hN x i t) a else 0) +
      rawIdealOutput hN S a₀ high low g M lam r q x i t a =
      FeedbackIdealScores.idealScores hN g V ν η S lam r a₀ x ⟨i,t⟩ a := by
  by_cases ht : t ∈ S
  · rw [if_pos ht,rawIdealOutput_good hN S a₀ high low g M lam r q x i t ht a]
    simp only [FeedbackIdealScores.idealScores,if_pos ht]
    ring
  · rw [if_neg ht,zero_add,rawIdealOutput_bad hN S a₀ high low hhigh g M lam r q
      (feedback V ν η) hq x i t ht a]
    simp only [FeedbackIdealScores.idealScores,if_neg ht]

#print axioms rawIdealOutput_good
#print axioms rawIdealOutput_bad
#print axioms rawIdealOutput_with_original_eq_idealScores
#print axioms exists_original_payoff_bound
end KM.FeedbackActuatorIdealOutput
