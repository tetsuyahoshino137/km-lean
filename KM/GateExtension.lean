import KM.FiniteStateBuilder
import KM.ReadStates

/-! A concrete one-coordinate gate extension on two existing players.
This is a special construction, not the full actuator lemma. -/
noncomputable section
namespace KM.GateExtension
open scoped BigOperators
local instance gateExtensionPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance gateExtensionBoolDecidableEq : DecidableEq Bool := Classical.decEq Bool

abbrev Actions (A B : Type) : Bool → Type | false => A | true => B
abbrev Types (S T : Type) : Bool → Type | false => S ⊕ Unit | true => T ⊕ Unit

instance actions_fintype {A B : Type} [Fintype A] [Fintype B] (i : Bool) :
    Fintype (Actions A B i) := by cases i <;> infer_instance
instance types_fintype {S T : Type} [Fintype S] [Fintype T] (i : Bool) :
    Fintype (Types S T i) := by cases i <;> infer_instance

inductive Extra where | read | internal | output deriving DecidableEq, Fintype
@[simp] theorem sum_extra (f : Extra → ℝ) :
    ∑ e, f e = f .read + f .internal + f .output := by
  change f .read + (f .internal + (f .output + 0)) = _
  ring

abbrev Atom (S T : Type) := (S × T) ⊕ Extra

def observe {S T : Type} (recipient : S) (source : T) : Atom S T → ∀ i, Types S T i
  | .inl st, false => .inl st.1
  | .inl st, true => .inl st.2
  | .inr .read, false => .inr ()
  | .inr .read, true => .inl source
  | .inr .internal, false => .inr ()
  | .inr .internal, true => .inr ()
  | .inr .output, false => .inl recipient
  | .inr .output, true => .inr ()

theorem observe_injective {S T : Type} (recipient : S) (source : T) :
    Function.Injective (observe recipient source) := by
  intro x y h
  have hf := congrFun h false
  have ht := congrFun h true
  cases x with
  | inl st =>
    cases y with
    | inl uv =>
      simp only [observe, Sum.inl.injEq] at hf ht
      exact congrArg Sum.inl (Prod.ext hf ht)
    | inr e => cases e <;> simp [observe] at hf ht
  | inr e =>
    cases y with
    | inl uv => cases e <;> simp [observe] at hf ht
    | inr e' => cases e <;> cases e' <;> simp_all [observe]

variable {S T A B : Type} [Fintype S] [Fintype T] [Fintype A] [Fintype B]

def rawWeight (p : DiscreteProb (S × T)) (r varpi : ℝ) : Atom S T → ℝ
  | .inl st => p st
  | .inr .read => r
  | .inr .internal => r
  | .inr .output => varpi

def totalWeight (r varpi : ℝ) := 1+2*r+varpi

theorem rawWeight_sum (p : DiscreteProb (S × T)) (r varpi : ℝ) :
    ∑ ω, rawWeight p r varpi ω = totalWeight r varpi := by
  simp only [Fintype.sum_sum_type, sum_extra, rawWeight, DiscreteProb.finite_total]
  unfold totalWeight
  ring

theorem totalWeight_pos {r varpi : ℝ} (hr : 0 < r) (hv : 0 < varpi) :
    0 < totalWeight r varpi := by unfold totalWeight; positivity

def atomPrior (p : DiscreteProb (S × T)) (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi) :
    DiscreteProb (Atom S T) := NoisePrior.ofFinite
  (fun ω => rawWeight p r varpi ω / totalWeight r varpi) (by
    constructor
    · intro ω
      apply div_nonneg _ (totalWeight_pos hr hv).le
      cases ω with
      | inl st => exact p.nonneg st
      | inr e => cases e <;> simp only [rawWeight] <;> positivity
    · rw [← Finset.sum_div, rawWeight_sum]
      exact div_self (ne_of_gt (totalWeight_pos hr hv)))

theorem atomPrior_mass (p : DiscreteProb (S × T)) (r varpi : ℝ)
    (hr : 0 < r) (hv : 0 < varpi) (ω : Atom S T) :
    atomPrior p r varpi hr hv ω = rawWeight p r varpi ω / totalWeight r varpi := rfl

/-- Positive original type marginals are expressed by a positive atom in
each finite row and column. These are domain conditions, not equilibrium assumptions. -/
theorem observe_reachable (p : DiscreteProb (S × T)) (recipient : S) (source : T)
    (hS : ∀ s, ∃ t, 0 < p (s,t)) (hT : ∀ t, ∃ s, 0 < p (s,t))
    (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi) :
    ∀ i ti, ∃ ω, observe recipient source ω i = ti ∧ 0 < atomPrior p r varpi hr hv ω := by
  intro i ti
  cases i with
  | false =>
    cases ti with
    | inl s =>
      obtain ⟨t, ht⟩ := hS s
      exact ⟨.inl (s,t), rfl, div_pos ht (totalWeight_pos hr hv)⟩
    | inr u =>
      cases u
      exact ⟨.inr .internal, rfl, div_pos hr (totalWeight_pos hr hv)⟩
  | true =>
    cases ti with
    | inl t =>
      obtain ⟨s, hs⟩ := hT t
      exact ⟨.inl (s,t), rfl, div_pos hs (totalWeight_pos hr hv)⟩
    | inr u =>
      cases u
      exact ⟨.inr .internal, rfl, div_pos hr (totalWeight_pos hr hv)⟩

def helperPayoff {C : Type} (high low : C) (gain : ℝ) (a : C) : ℝ :=
  if a = high then gain else if a = low then 0 else -1

def atomPayoff (g : BaseGame Bool (Actions A B))
    (Rhigh Rlow : A) (Chigh Clow b : B) (c d r : ℝ) :
    Bool → ActionProfile Bool (Actions A B) → Atom S T → ℝ
  | false, a, .inl _ => g false a
  | true, a, .inl _ => g true a
  | false, a, .inr .read => helperPayoff Rhigh Rlow
      ((c*(if a true = b then 1 else 0)+d)/r) (a false)
  | true, a, .inr .read => g true a
  | false, a, .inr .internal => helperPayoff Rhigh Rlow
      (-(if a true = Chigh then 1 else 0)/r) (a false)
  | true, a, .inr .internal => helperPayoff Chigh Clow
      (((if a false = Rhigh then 1 else 0)-1/2)/r) (a true)
  | false, a, .inr .output => g false a
  | true, _, .inr .output => 0

variable (p : DiscreteProb (S × T)) (recipient : S) (source : T)
  (hS : ∀ s, ∃ t, 0 < p (s,t)) (hT : ∀ t, ∃ s, 0 < p (s,t))
  (g : BaseGame Bool (Actions A B)) (Rhigh Rlow : A) (Chigh Clow b : B)
  (c d r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

def game : Elaboration Bool (Actions A B) := FiniteStateBuilder.build
  (atomPrior p r varpi hr hv) (observe recipient source)
  (observe_reachable p recipient source hS hT r varpi hr hv)
  (atomPayoff g Rhigh Rlow Chigh Clow b c d r)

theorem game_finite : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).IsFinite :=
  fun i => by change Finite (Types S T i); infer_instance

theorem original_normal (i : Bool) (ti : match i with | false => S | true => T) :
    (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).IsNormal g i
      (by cases i <;> exact .inl ti) := by
  apply (FiniteStateBuilder.build_normal_iff _ _ _ _ (observe_injective recipient source) g i _).mpr
  intro ω hω _ a
  cases i <;> cases ω with
  | inl st => rfl
  | inr e => cases e <;> simp_all [observe, atomPayoff]



theorem payoff_at_atom (i : Bool) (a : ActionProfile Bool (Actions A B)) (ω : Atom S T) :
    (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).payoff i a (observe recipient source ω) =
      atomPayoff g Rhigh Rlow Chigh Clow b c d r i a ω :=
  FiniteStateBuilder.atomPayoff_at_atom (observe recipient source)
    (observe_injective recipient source) (atomPayoff g Rhigh Rlow Chigh Clow b c d r) i a ω

theorem read_source_payoff (a : ActionProfile Bool (Actions A B)) :
    (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).payoff true a (observe recipient source (.inr .read)) = g true a :=
  payoff_at_atom p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv true a (.inr .read)

theorem output_recipient_payoff (a : ActionProfile Bool (Actions A B)) :
    (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).payoff false a (observe recipient source (.inr .output)) = g false a :=
  payoff_at_atom p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv false a (.inr .output)

theorem output_helper_passive (a : ActionProfile Bool (Actions A B)) :
    (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).payoff true a (observe recipient source (.inr .output)) = 0 :=
  payoff_at_atom p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv true a (.inr .output)

def atomExpectation (σ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).Strategy) (i : Bool) (a : Actions A B i) (ω : Atom S T) : ℝ :=
  ∑ v : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).OpponentAction i, (∏ j : {j : Bool // j ≠ i}, σ j ((observe recipient source) ω j) (v j)) *
    atomPayoff g Rhigh Rlow Chigh Clow b c d r i ((game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).insertAction i a v) ω

private theorem opponent_constant (σ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).Strategy) (i : Bool) (ω : Atom S T) (z : ℝ) :
    (∑ v : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).OpponentAction i, (∏ j : {j : Bool // j ≠ i}, σ j ((observe recipient source) ω j) (v j)) * z) = z := by
  rw [← Finset.sum_mul]
  have ht := (independentAction {j : Bool // j ≠ i} (fun j => Actions A B j)
    (fun j => σ j ((observe recipient source) ω j))).finite_total
  change (∑ v : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).OpponentAction i, ∏ j : {j : Bool // j ≠ i}, σ j ((observe recipient source) ω j) (v j)) = 1 at ht
  rw [ht, one_mul]

theorem expectation_read (σ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).Strategy) (a : A) :
    atomExpectation p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv
      σ false a (.inr .read) =
      if a = Rhigh then (c*σ true (.inl source) b+d)/r else if a = Rlow then 0 else -1 := by
  classical
  unfold atomExpectation
  by_cases hh : a = Rhigh
  · subst a
    simp only [atomPayoff, Elaboration.insertAction, helperPayoff, ↓reduceDIte,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    exact independentAction_expectation_affine_indicator
      (fun k : {k : Bool // k ≠ false} => σ k ((observe recipient source) (.inr .read) k))
      ⟨true, by simp⟩ b c d
  · by_cases hl : a = Rlow
    · subst a
      simp [atomPayoff, Elaboration.insertAction, helperPayoff, hh]
    · simp only [atomPayoff, Elaboration.insertAction, helperPayoff, hh, hl, ↓reduceDIte,
        Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact opponent_constant p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv
        σ false (.inr .read) (-1)


theorem expectation_controller_internal (σ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).Strategy) (a : A) :
    atomExpectation p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ false a (.inr .internal) =
      if a = Rhigh then -(σ true (.inr ()) Chigh)/r else if a = Rlow then 0 else -1 := by
  classical
  unfold atomExpectation
  by_cases hh : a = Rhigh
  · subst a
    simp only [atomPayoff, Elaboration.insertAction, helperPayoff, ↓reduceDIte,
      Bool.true_eq_false, ↓reduceIte]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    have h := independentAction_expectation_affine_indicator
      (fun k : {k : Bool // k ≠ false} => σ k (observe recipient source (.inr .internal) k))
      ⟨true, by simp⟩ Chigh (-1) 0
    simpa only [neg_one_mul, add_zero] using h
  · by_cases hl : a = Rlow
    · subst a
      simp [atomPayoff, Elaboration.insertAction, helperPayoff, hh]
    · simp only [atomPayoff, Elaboration.insertAction, helperPayoff, hh, hl, ↓reduceDIte,
        ↓reduceIte]
      exact opponent_constant p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ false (.inr .internal) (-1)

theorem expectation_output_internal (σ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).Strategy) (a : B) :
    atomExpectation p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ true a (.inr .internal) =
      if a = Chigh then (σ false (.inr ()) Rhigh-1/2)/r else if a = Clow then 0 else -1 := by
  classical
  unfold atomExpectation
  by_cases hh : a = Chigh
  · subst a
    simp only [atomPayoff, Elaboration.insertAction, helperPayoff, ↓reduceDIte,
      Bool.false_eq_true, ↓reduceIte]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    have h := independentAction_expectation_affine_indicator
      (fun k : {k : Bool // k ≠ true} => σ k (observe recipient source (.inr .internal) k))
      ⟨false, by simp⟩ Rhigh 1 (-(1/2))
    simpa only [one_mul, ← sub_eq_add_neg] using h
  · by_cases hl : a = Clow
    · subst a
      simp [atomPayoff, Elaboration.insertAction, helperPayoff, hh]
    · simp only [atomPayoff, Elaboration.insertAction, helperPayoff, hh, hl, ↓reduceDIte,
        ↓reduceIte]
      exact opponent_constant p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ true (.inr .internal) (-1)

theorem expectation_output_passive (σ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).Strategy) (a : B) :
    atomExpectation p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ true a (.inr .output) = 0 := by
  simp [atomExpectation, atomPayoff]

theorem controller_numerator (σ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).Strategy) (a : A) :
    (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).expectedPayoffNumerator σ false (.inr ()) a =
      if a = Rhigh then
        (c*σ true (.inl source) b+d-σ true (.inr ()) Chigh)/totalWeight r varpi
      else if a = Rlow then 0 else -2*r/totalWeight r varpi := by
  letI controllerTypesDecidableEq : DecidableEq (S ⊕ Unit) := Classical.decEq _
  unfold Elaboration.expectedPayoffNumerator
  unfold game
  rw [FiniteStateBuilder.build_interimNumerator (atomPrior p r varpi hr hv)
    (observe recipient source) (observe_reachable p recipient source hS hT r varpi hr hv)
    (atomPayoff g Rhigh Rlow Chigh Clow b c d r) (observe_injective recipient source)
    σ false (.inr ()) a]
  change (∑ ω, if observe recipient source ω false = Sum.inr () then
    atomPrior p r varpi hr hv ω * atomExpectation p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ false a ω else 0) = _
  simp only [Fintype.sum_sum_type, sum_extra, observe, Sum.inl_ne_inr, ↓reduceIte,
    Finset.sum_const_zero, zero_add, add_zero]
  rw [expectation_read p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv, expectation_controller_internal p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv]
  simp only [atomPrior_mass, rawWeight]
  by_cases hh : a = Rhigh
  · subst a
    simp only [↓reduceIte]
    field_simp [ne_of_gt hr, ne_of_gt (totalWeight_pos hr hv)]
    <;> ring
  · by_cases hl : a = Rlow
    · subst a
      simp [hh]
    · simp [hh, hl, neg_div]
      ring

theorem output_numerator (σ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).Strategy) (a : B) :
    (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).expectedPayoffNumerator σ true (.inr ()) a =
      if a = Chigh then
        (σ false (.inr ()) Rhigh-1/2)/totalWeight r varpi
      else if a = Clow then 0 else -r/totalWeight r varpi := by
  letI outputTypesDecidableEq : DecidableEq (T ⊕ Unit) := Classical.decEq _
  unfold Elaboration.expectedPayoffNumerator
  unfold game
  rw [FiniteStateBuilder.build_interimNumerator (atomPrior p r varpi hr hv)
    (observe recipient source) (observe_reachable p recipient source hS hT r varpi hr hv)
    (atomPayoff g Rhigh Rlow Chigh Clow b c d r) (observe_injective recipient source)
    σ true (.inr ()) a]
  change (∑ ω, if observe recipient source ω true = Sum.inr () then
    atomPrior p r varpi hr hv ω * atomExpectation p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ true a ω else 0) = _
  simp only [Fintype.sum_sum_type, sum_extra, observe, Sum.inl_ne_inr, ↓reduceIte,
    Finset.sum_const_zero, zero_add, add_zero]
  rw [expectation_output_internal p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv, expectation_output_passive p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv]
  simp only [atomPrior_mass, rawWeight, mul_zero, add_zero]
  by_cases hh : a = Chigh
  · subst a
    simp only [↓reduceIte]
    field_simp [ne_of_gt hr, ne_of_gt (totalWeight_pos hr hv)]
  · by_cases hl : a = Clow
    · subst a
      simp [hh]
    · simp [hh, hl, neg_div]


/-- The exact clipped value holds in every BNE of this actual finite
elaboration. No incentive formula or equilibrium existence is assumed. -/
theorem every_bne_output (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (σ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).Strategy) (hσ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).IsBNE σ) :
    σ true (.inr ()) Chigh = clip01 (c*σ true (.inl source) b+d) := by
  refine (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).bne_gate_output_eq_clip hσ false true (.inr ()) (.inr ())
    Rhigh Rlow Chigh Clow hR hC ?_ ?_ (c*σ true (.inl source) b+d)
    (1/totalWeight r varpi) (1/totalWeight r varpi)
    (one_div_pos.mpr (totalWeight_pos hr hv))
    (one_div_pos.mpr (totalWeight_pos hr hv)) ?_ ?_
  · intro a hah hal
    rw [controller_numerator p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ a, controller_numerator p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ Rlow]
    simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hR), ↓reduceIte]
    exact div_neg_of_neg_of_pos (by nlinarith) (totalWeight_pos hr hv)
  · intro a hah hal
    rw [output_numerator p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ a, output_numerator p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ Clow]
    simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hC), ↓reduceIte]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hr) (totalWeight_pos hr hv)
  · rw [controller_numerator p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ Rhigh, controller_numerator p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ Rlow]
    simp only [if_neg (Ne.symm hR), ↓reduceIte, sub_zero]
    ring
  · rw [output_numerator p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ Chigh, output_numerator p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv σ Clow]
    simp only [if_neg (Ne.symm hC), ↓reduceIte, sub_zero]
    ring

theorem game_bne_exists : ∃ σ : (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).Strategy, (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).IsBNE σ := by
  letI gateActionNonempty : ∀ i, Nonempty (Actions A B i) := fun i => by
    cases i
    · exact ⟨Rhigh⟩
    · exact ⟨Chigh⟩
  exact (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).bne_exists (game_finite p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv)

/-- The old common prior is retained with raw total mass one. -/
theorem old_prior (st : S × T) :
    (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).prior (observe recipient source (.inl st)) = p st / totalWeight r varpi := by
  exact FiniteStateBuilder.build_prior_at_atom (atomPrior p r varpi hr hv)
    (observe recipient source) (observe_reachable p recipient source hS hT r varpi hr hv)
    (atomPayoff g Rhigh Rlow Chigh Clow b c d r) (observe_injective recipient source) (.inl st)

/-- The prescribed output weight is varpi before the common normalization. -/
theorem output_prior :
    (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).prior (observe recipient source (.inr .output)) = varpi / totalWeight r varpi := by
  exact FiniteStateBuilder.build_prior_at_atom (atomPrior p r varpi hr hv)
    (observe recipient source) (observe_reachable p recipient source hS hT r varpi hr hv)
    (atomPayoff g Rhigh Rlow Chigh Clow b c d r) (observe_injective recipient source) (.inr .output)

theorem internal_and_read_prior :
    (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).prior (observe recipient source (.inr .read)) +
      (game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d r varpi hr hv).prior (observe recipient source (.inr .internal)) = 2*r / totalWeight r varpi := by
  unfold game
  rw [FiniteStateBuilder.build_prior_at_atom (atomPrior p r varpi hr hv)
    (observe recipient source) (observe_reachable p recipient source hS hT r varpi hr hv)
    (atomPayoff g Rhigh Rlow Chigh Clow b c d r) (observe_injective recipient source),
    FiniteStateBuilder.build_prior_at_atom (atomPrior p r varpi hr hv)
    (observe recipient source) (observe_reachable p recipient source hS hT r varpi hr hv)
    (atomPayoff g Rhigh Rlow Chigh Clow b c d r) (observe_injective recipient source)]
  change r / totalWeight r varpi + r / totalWeight r varpi = _
  ring


/-- The row/column positivity assumptions are exactly strict positive finite
original marginal probabilities, without requiring every state to be supported. -/
theorem positive_row_iff (s : S) :
    (0 < ∑ t : T, p (s,t)) ↔ ∃ t, 0 < p (s,t) := by
  rw [Finset.sum_pos_iff_of_nonneg (fun t _ => p.nonneg (s,t))]
  simp

theorem positive_column_iff (t : T) :
    (0 < ∑ s : S, p (s,t)) ↔ ∃ s, 0 < p (s,t) := by
  rw [Finset.sum_pos_iff_of_nonneg (fun s _ => p.nonneg (s,t))]
  simp

/-- One coordinate gate with arbitrarily small total raw read/internal mass,
while the output raw mass is the externally prescribed positive varpi. -/
theorem exists_small_coordinate_gate (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (q : ℝ) (hq : 0 < q), 2*q < τ ∧
      let E := game p recipient source hS hT g Rhigh Rlow Chigh Clow b c d q varpi hq hv
      E.IsFinite ∧
      (∀ s : S, E.IsNormal g false (.inl s)) ∧
      (∀ t : T, E.IsNormal g true (.inl t)) ∧
      (∀ st : S × T, E.prior (observe recipient source (.inl st)) =
        p st / totalWeight q varpi) ∧
      E.prior (observe recipient source (.inr .output)) = varpi / totalWeight q varpi ∧
      (∃ σ : E.Strategy, E.IsBNE σ) ∧
      ∀ σ : E.Strategy, E.IsBNE σ →
        σ true (.inr ()) Chigh = clip01 (c*σ true (.inl source) b+d) := by
  have hq : 0 < τ/4 := by positivity
  refine ⟨τ/4, hq, by linarith, ?_⟩
  dsimp only
  refine ⟨game_finite p recipient source hS hT g Rhigh Rlow Chigh Clow b c d (τ/4) varpi hq hv,
    (fun s => original_normal p recipient source hS hT g Rhigh Rlow Chigh Clow b c d (τ/4) varpi hq hv false s),
    (fun t => original_normal p recipient source hS hT g Rhigh Rlow Chigh Clow b c d (τ/4) varpi hq hv true t),
    old_prior p recipient source hS hT g Rhigh Rlow Chigh Clow b c d (τ/4) varpi hq hv,
    output_prior p recipient source hS hT g Rhigh Rlow Chigh Clow b c d (τ/4) varpi hq hv,
    game_bne_exists p recipient source hS hT g Rhigh Rlow Chigh Clow b c d (τ/4) varpi hq hv, ?_⟩
  exact every_bne_output p recipient source hS hT g Rhigh Rlow Chigh Clow b c d (τ/4) varpi hq hv hR hC

/-- The manuscript's action-cardinality assumptions supply the two distinct
helper actions in each of the two existing players' action sets. -/
theorem exists_designated_actions (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B) :
    ∃ (ah al : A) (bh bl : B), ah ≠ al ∧ bh ≠ bl := by
  obtain ⟨ah, al, ha⟩ := (Fintype.one_lt_card_iff).mp (show 1 < Fintype.card A from hA)
  obtain ⟨bh, bl, hb⟩ := (Fintype.one_lt_card_iff).mp (show 1 < Fintype.card B from hB)
  exact ⟨ah, al, bh, bl, ha, hb⟩

#print axioms exists_small_coordinate_gate

#print axioms every_bne_output
#print axioms game_bne_exists

#print axioms controller_numerator
#print axioms output_numerator

#print axioms original_normal
#print axioms expectation_read
end KM.GateExtension
