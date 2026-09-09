import KM.FeedbackMergedOutputStates

/-! Original payoff tables on the actual merged finite game. Good types
receive g everywhere; bad types receive their designated output tables only. -/
noncomputable section
namespace KM.FeedbackMergedPayoff
open scoped BigOperators
open FiniteComponentMerge
variable {I K : Type} [Fintype I] [Fintype K]
  {A O : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]
  (E : K → Elaboration I A) [∀ k i, Fintype ((E k).Types i)]
  (original : ∀ k i, O i → (E k).Types i)
  {B : K → Type} [∀ k, Fintype (B k)] (output : ∀ k, B k → (E k).State)
local instance mergedPayoffIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergedPayoffPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable (S : ∀ i, Set (O i)) (g : BaseGame I A)
  (V : K → I → ActionProfile I A → ℝ)

/-- This is a literal finite state/action payoff table, not an equilibrium
or incentive certificate. Only the component index of a matching output label matters. -/
def originalPayoff (i : I) (a : ActionProfile I A) (t : FiniteComponentMerge.State E original) : ℝ :=
  match t i with
  | .inl o => if o ∈ S i then g i a else
      ∑ b : OutputAtom (B := B), if outputState E original output b = t then V b.1 i a else 0
  | .inr _ => 0

theorem originalPayoff_good (i : I) (o : O i) (ho : o ∈ S i)
    (t : FiniteComponentMerge.State E original) (ht : t i = .inl o) (a : ActionProfile I A) :
    originalPayoff E original output S g V i a t = g i a := by
  simp only [originalPayoff,ht,if_pos ho]

theorem originalPayoff_bad_off_output (i : I) (o : O i) (ho : o ∉ S i)
    (t : FiniteComponentMerge.State E original) (ht : t i = .inl o)
    (hout : t ∉ Set.range (outputState E original output)) (a : ActionProfile I A) :
    originalPayoff E original output S g V i a t = 0 := by
  simp only [originalPayoff,ht,if_neg ho]
  apply Finset.sum_eq_zero
  intro b _
  exact if_neg (fun hb => hout ⟨b,hb⟩)

variable (houtput : ∀ k, Function.Injective (output k))
  (hprivate : ∀ k b, ∃ i, output k b i ∉ Set.range (original k i))

include houtput hprivate in
theorem originalPayoff_at_output (b : OutputAtom (B := B)) (i : I) (o : O i)
    (ht : outputState E original output b i = .inl o) (a : ActionProfile I A) :
    originalPayoff E original output S g V i a (outputState E original output b) =
      if o ∈ S i then g i a else V b.1 i a := by
  simp only [originalPayoff,ht]
  split_ifs
  · rfl
  · simp only [(outputState_injective E original output houtput hprivate).eq_iff]
    simp

include hprivate in
theorem originalPayoff_bad_original (i : I) (o : ∀ i, O i) (ho : o i ∉ S i)
    (a : ActionProfile I A) :
    originalPayoff E original output S g V i a (FiniteComponentMerge.originalState E original o) = 0 := by
  apply originalPayoff_bad_off_output E original output S g V i (o i) ho _ rfl
  rintro ⟨b,hb⟩
  exact output_ne_original E original output hprivate b o hb

variable (hinj : ∀ k i, Function.Injective (original k i))
  (q : DiscreteProb K) (hq : ∀ k, 0 < q k)

abbrev game : Elaboration I A := FiniteComponentMerge.game E original hinj q hq
  (originalPayoff E original output S g V)

theorem game_good_normal (i : I) (o : O i) (ho : o ∈ S i) :
    (game E original output S g V hinj q hq).IsNormal g i (.inl o) := by
  apply FiniteComponentMerge.original_normal
  intro t ht _ a
  exact originalPayoff_good E original output S g V i o ho t ht a

theorem game_bne_exists [∀ i, Nonempty (A i)] :
    ∃ σ, (game E original output S g V hinj q hq).IsBNE σ :=
  FiniteComponentMerge.game_bne_exists E original hinj q hq _

variable (σ : (game E original output S g V hinj q hq).Strategy)

theorem every_bne_restricts
    (hzero : ∀ k i o, (E k).IsNormal 0 i (original k i o))
    (hσ : (game E original output S g V hinj q hq).IsBNE σ) (k : K) :
    (E k).IsBNE (FiniteComponentMerge.restriction E original hinj q hq
      (originalPayoff E original output S g V) σ k) :=
  FiniteComponentMerge.restriction_bne E original hinj q hq _ σ hzero hσ k

/-- The centered binary payoff used for a bad non-reference action. -/
def badBlockPayoff (R C : I) (M : ℝ) (high : A C) (target : A R)
    (i : I) (a : ActionProfile I A) : ℝ :=
  if i = R ∧ a R = target then 2 * M * ((if a C = high then 1 else 0) - 1/2) else 0

theorem badBlockPayoff_other_action (R C : I) (M : ℝ) (high : A C) (target : A R)
    (a : ActionProfile I A) (ha : a R ≠ target) :
    badBlockPayoff R C M high target R a = 0 := by
  simp [badBlockPayoff,ha]

theorem badBlockPayoff_other_player (R C : I) (M : ℝ) (high : A C) (target : A R)
    (i : I) (hi : i ≠ R) (a : ActionProfile I A) :
    badBlockPayoff R C M high target i a = 0 := by
  simp [badBlockPayoff,hi]

theorem badBlockPayoff_target_action (R C : I) (M : ℝ) (high : A C) (target : A R)
    (a : ActionProfile I A) (ha : a R = target) :
    badBlockPayoff R C M high target R a = 2 * M * ((if a C = high then 1 else 0) - 1/2) := by
  simp only [badBlockPayoff,ha,and_self,↓reduceIte]


theorem badBlockPayoff_abs_le (R C : I) (M : ℝ) (hM : 0 ≤ M) (high : A C)
    (target : A R) (i : I) (a : ActionProfile I A) :
    |badBlockPayoff R C M high target i a| ≤ M := by
  unfold badBlockPayoff
  split_ifs <;> norm_num [abs_mul,abs_of_nonneg hM] <;> nlinarith

end KM.FeedbackMergedPayoff
