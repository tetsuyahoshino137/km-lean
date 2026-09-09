import KM.FeedbackMergedPayoff

/-! Exact partition and residual bounds for actual original-type interim
numerators in the merged game. All states are included in the partition. -/
noncomputable section
namespace KM.FeedbackMergedPayoff
open scoped BigOperators
open FiniteComponentMerge
variable {I K : Type} [Fintype I] [Fintype K]
  {A O : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]
  (E : K → Elaboration I A) [∀ k i, Fintype ((E k).Types i)]
  (original : ∀ k i, O i → (E k).Types i)
  {B : K → Type} [∀ k, Fintype (B k)] (output : ∀ k, B k → (E k).State)
  (S : ∀ i, Set (O i)) (g : BaseGame I A) (V : K → I → ActionProfile I A → ℝ)
  (hinj : ∀ k i, Function.Injective (original k i))
  (q : DiscreteProb K) (hq : ∀ k, 0 < q k)
local instance mergedNumeratorIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergedNumeratorPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable (σ : (game E original output S g V hinj q hq).Strategy)

def originalNumerator (i : I) (o : O i) (a : A i) : ℝ :=
  ∑ p : ∀ i, O i, (game E original output S g V hinj q hq).interimNumerator σ i (.inl o) a
    (FiniteComponentMerge.originalState E original p)

def outputNumerator (i : I) (o : O i) (a : A i) : ℝ :=
  ∑ b : OutputAtom (B := B), (game E original output S g V hinj q hq).interimNumerator σ i (.inl o) a
    (outputState E original output b)

def residualNumerator (i : I) (o : O i) (a : A i) : ℝ :=
  ∑ t : FiniteComponentMerge.State E original,
    if t ∉ Set.range (FiniteComponentMerge.originalState E original) ∧
      t ∉ Set.range (outputState E original output) then
      (game E original output S g V hinj q hq).interimNumerator σ i (.inl o) a t else 0

def residualMass : ℝ :=
  ∑ t : FiniteComponentMerge.State E original,
    if t ∉ Set.range (FiniteComponentMerge.originalState E original) ∧
      t ∉ Set.range (outputState E original output) then prior E original q t else 0

variable (houtput : ∀ k, Function.Injective (output k))
  (hprivate : ∀ k b, ∃ i, output k b i ∉ Set.range (original k i))

include houtput hprivate in
theorem numerator_decomposition (i : I) (o : O i) (a : A i) :
    (game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a =
      originalNumerator E original output S g V hinj q hq σ i o a +
      outputNumerator E original output S g V hinj q hq σ i o a +
      residualNumerator E original output S g V hinj q hq σ i o a := by
  rw [Elaboration.expectedPayoffNumerator, tsum_fintype]
  exact sum_partition E original output houtput hprivate _

theorem interimNumerator_bad_off_output (i : I) (o : O i) (ho : o ∉ S i)
    (a : A i) (t : FiniteComponentMerge.State E original)
    (hout : t ∉ Set.range (outputState E original output)) :
    (game E original output S g V hinj q hq).interimNumerator σ i (.inl o) a t = 0 := by
  unfold Elaboration.interimNumerator
  split_ifs with ht
  · have he : (game E original output S g V hinj q hq).payoffAtState σ i a t = 0 := by
      unfold Elaboration.payoffAtState
      apply Finset.sum_eq_zero
      intro b _
      rw [FiniteComponentMerge.payoff_original E original hinj q hq _ i o t ht,
        originalPayoff_bad_off_output E original output S g V i o ho t ht hout, mul_zero]
    rw [he,mul_zero]
  · rfl

include hprivate in
theorem originalNumerator_bad (i : I) (o : O i) (ho : o ∉ S i) (a : A i) :
    originalNumerator E original output S g V hinj q hq σ i o a = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  apply interimNumerator_bad_off_output E original output S g V hinj q hq σ i o ho a
  rintro ⟨b,hb⟩
  exact output_ne_original E original output hprivate b p hb

theorem residualNumerator_bad (i : I) (o : O i) (ho : o ∉ S i) (a : A i) :
    residualNumerator E original output S g V hinj q hq σ i o a = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  split_ifs with ht
  · exact interimNumerator_bad_off_output E original output S g V hinj q hq σ i o ho a t ht.2
  · rfl

include houtput hprivate in
theorem bad_numerator_eq_output (i : I) (o : O i) (ho : o ∉ S i) (a : A i) :
    (game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a =
      outputNumerator E original output S g V hinj q hq σ i o a := by
  rw [numerator_decomposition E original output S g V hinj q hq σ houtput hprivate,
    originalNumerator_bad E original output S g V hinj q hq σ hprivate i o ho,
    residualNumerator_bad E original output S g V hinj q hq σ i o ho, zero_add, add_zero]

theorem good_interimNumerator_abs_le (i : I) (o : O i) (ho : o ∈ S i)
    (a : A i) (t : FiniteComponentMerge.State E original) (G : ℝ) (hG : 0 ≤ G)
    (hg : ∀ a, |g i a| ≤ G) :
    |(game E original output S g V hinj q hq).interimNumerator σ i (.inl o) a t| ≤
      prior E original q t * G := by
  unfold Elaboration.interimNumerator
  split_ifs with ht
  · rw [abs_mul, abs_of_nonneg ((game E original output S g V hinj q hq).prior.nonneg t)]
    apply mul_le_mul_of_nonneg_left _ ((prior E original q).nonneg t)
    apply Elaboration.payoffAtState_abs_le
    intro b
    rw [FiniteComponentMerge.payoff_original E original hinj q hq _ i o t ht,
      originalPayoff_good E original output S g V i o ho t ht]
    exact hg b
  · simpa only [abs_zero] using mul_nonneg ((prior E original q).nonneg t) hG

theorem residualNumerator_good_abs_le (i : I) (o : O i) (ho : o ∈ S i)
    (a : A i) (G : ℝ) (hG : 0 ≤ G) (hg : ∀ a, |g i a| ≤ G) :
    |residualNumerator E original output S g V hinj q hq σ i o a| ≤
      residualMass E original output q * G := by
  unfold residualNumerator residualMass
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro t _
  split_ifs with ht
  · exact good_interimNumerator_abs_le E original output S g V hinj q hq σ i o ho a t G hG hg
  · simp

include houtput hprivate in
theorem good_numerator_approximation (i : I) (o : O i) (ho : o ∈ S i)
    (a : A i) (G : ℝ) (hG : 0 ≤ G) (hg : ∀ a, |g i a| ≤ G) :
    |(game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a -
      originalNumerator E original output S g V hinj q hq σ i o a -
      outputNumerator E original output S g V hinj q hq σ i o a| ≤
      residualMass E original output q * G := by
  rw [numerator_decomposition E original output S g V hinj q hq σ houtput hprivate]
  convert residualNumerator_good_abs_le E original output S g V hinj q hq σ i o ho a G hG hg using 1
  congr 1
  ring

include houtput hprivate in
theorem output_label_numerator (b : OutputAtom (B := B)) (i : I) (o : O i) (a : A i) :
    (game E original output S g V hinj q hq).interimNumerator σ i (.inl o) a
        (outputState E original output b) =
      if outputState E original output b i = .inl o then
        prior E original q (outputState E original output b) *
        ∑ c : (game E original output S g V hinj q hq).OpponentAction i,
          (∏ j : {j : I // j ≠ i}, σ j (outputState E original output b j) (c j)) *
          (if o ∈ S i then g i ((game E original output S g V hinj q hq).insertAction i a c)
            else V b.1 i ((game E original output S g V hinj q hq).insertAction i a c))
      else 0 := by
  unfold Elaboration.interimNumerator
  by_cases ht : outputState E original output b i = .inl o
  · simp only [if_pos ht]
    congr 1
    unfold Elaboration.payoffAtState
    apply Finset.sum_congr rfl
    intro c _
    rw [FiniteComponentMerge.payoff_original E original hinj q hq _ i o _ ht,
      originalPayoff_at_output E original output S g V houtput hprivate b i o ht]
  · simp only [if_neg ht]

end KM.FeedbackMergedPayoff
