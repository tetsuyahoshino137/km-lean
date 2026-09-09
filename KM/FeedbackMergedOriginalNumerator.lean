import KM.FeedbackMergedNumerators
import KM.Targets

/-! The retained original-state numerator under the actual merged prior. -/
noncomputable section
namespace KM.FeedbackMergedPayoff
open scoped BigOperators
open FiniteComponentMerge
variable {I : Type} [Fintype I] {A O : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]
local instance mergedOriginalIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergedOriginalPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- The raw finite conditional base-game numerator, before division by
its own-type marginal. The entire opponent product stays under the prior sum. -/
def baseNumerator (p : DiscreteProb (∀ i, O i)) (y : ∀ i, O i → DiscreteProb (A i))
    (g : BaseGame I A) (i : I) (o : O i) (a : A i) : ℝ :=
  ∑ t : ∀ i, O i, if t i = o then p t * ∑ c : OpponentProfile A i,
    (∏ j : {j : I // j ≠ i}, y j (t j) (c j)) * g i (combineAction i a c) else 0

variable {K : Type} [Fintype K]
  (E : K → Elaboration I A) [∀ k i, Fintype ((E k).Types i)]
  (original : ∀ k i, O i → (E k).Types i)
  {B : K → Type} [∀ k, Fintype (B k)] (output : ∀ k, B k → (E k).State)
  (S : ∀ i, Set (O i)) (g : BaseGame I A) (V : K → I → ActionProfile I A → ℝ)
  (hinj : ∀ k i, Function.Injective (original k i))
  (q : DiscreteProb K) (hq : ∀ k, 0 < q k)
  (σ : (game E original output S g V hinj q hq).Strategy)

abbrev originalBehavior (i : I) (o : O i) : DiscreteProb (A i) := σ i (.inl o)

theorem originalNumerator_good (p : DiscreteProb (∀ i, O i)) (Z : ℝ)
    (hp : ∀ t, prior E original q (FiniteComponentMerge.originalState E original t) = p t / Z)
    (i : I) (o : O i) (ho : o ∈ S i) (a : A i) :
    originalNumerator E original output S g V hinj q hq σ i o a =
      baseNumerator p (originalBehavior E original output S g V hinj q hq σ) g i o a / Z := by
  unfold originalNumerator baseNumerator
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  unfold Elaboration.interimNumerator
  have he : FiniteComponentMerge.originalState E original t i = .inl o ↔ t i = o := Sum.inl.inj_iff
  simp only [he]
  by_cases ht : t i = o
  · simp only [if_pos ht]
    have ho' : FiniteComponentMerge.originalState E original t i = .inl o := by
      exact congrArg Sum.inl ht
    have hprior : (game E original output S g V hinj q hq).prior
        (FiniteComponentMerge.originalState E original t) = p t / Z := hp t
    rw [hprior]
    have hv : (game E original output S g V hinj q hq).payoffAtState σ i a
        (FiniteComponentMerge.originalState E original t) =
        ∑ c : OpponentProfile A i, (∏ j : {j : I // j ≠ i},
          originalBehavior E original output S g V hinj q hq σ j (t j) (c j)) *
          g i (combineAction i a c) := by
      unfold Elaboration.payoffAtState
      apply Finset.sum_congr rfl
      intro c _
      rw [FiniteComponentMerge.payoff_original E original hinj q hq _ i o _ ho',
        originalPayoff_good E original output S g V i o ho _ ho']
      rfl
    rw [hv]
    ring
  · simp only [if_neg ht, zero_div]

theorem originalNumerator_good_scaled (p : DiscreteProb (∀ i, O i)) (Z : ℝ) (hZ : Z ≠ 0)
    (hp : ∀ t, prior E original q (FiniteComponentMerge.originalState E original t) = p t / Z)
    (i : I) (o : O i) (ho : o ∈ S i) (a : A i) :
    Z * originalNumerator E original output S g V hinj q hq σ i o a =
      baseNumerator p (originalBehavior E original output S g V hinj q hq σ) g i o a := by
  rw [originalNumerator_good E original output S g V hinj q hq σ p Z hp i o ho a]
  field_simp

end KM.FeedbackMergedPayoff
