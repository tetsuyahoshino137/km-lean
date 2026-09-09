import KM.FeedbackMergedNumerators
import KM.FeedbackOutputLaw

/-! Actual merged output numerators expressed through actual joint laws.
The approximation bound uses their computed TV distances, not an assumed
incentive or numerator certificate. -/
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
local instance mergedErrorIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergedErrorKDecidableEq : DecidableEq K := Classical.decEq K
local instance mergedErrorPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable (σ : (game E original output S g V hinj q hq).Strategy)
  (houtput : ∀ k, Function.Injective (output k))
  (hprivate : ∀ k b, ∃ i, output k b i ∉ Set.range (original k i))
  (hmass : ∀ k, 0 < FeedbackOutputLaw.mass (E k) (output k))

abbrev componentStrategy (k : K) : (E k).Strategy :=
  FiniteComponentMerge.restriction E original hinj q hq (originalPayoff E original output S g V) σ k

def effectivePayoff (k : K) (i : I) (o : O i) (a : A i) (c : (E k).OpponentAction i) : ℝ :=
  if o ∈ S i then g i ((E k).insertAction i a c) else V k i ((E k).insertAction i a c)

include houtput hprivate in
/-- The set J records precisely which blocks have this original recipient.
This is a property of the fixed output states, with no strategy dependence. -/
theorem outputNumerator_eq_laws (i : I) (o : O i) (a : A i) (J : Finset K)
    (hJ : ∀ k b, outputState E original output ⟨k,b⟩ i = .inl o ↔ k ∈ J) :
    outputNumerator E original output S g V hinj q hq σ i o a =
      ∑ k, if k ∈ J then q k * FeedbackOutputLaw.mass (E k) (output k) *
        ∑ c, FeedbackOutputLaw.law (E k) (output k) (hmass k)
          (componentStrategy E original output S g V hinj q hq σ k) i c *
          effectivePayoff E S g V k i o a c else 0 := by
  unfold outputNumerator
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [output_label_numerator E original output S g V hinj q hq σ houtput hprivate]
  simp only [hJ]
  by_cases hk : k ∈ J
  · simp only [if_pos hk]
    simp_rw [output_prior E original output hprivate q]
    have he := FeedbackOutputLaw.weighted_expectation (E k) (output k) (hmass k)
      (componentStrategy E original output S g V hinj q hq σ k) i
      (effectivePayoff E S g V k i o a)
    have he' := congrArg (fun x : ℝ => q k * x) he
    simpa only [componentStrategy, FiniteComponentMerge.restriction, outputState,
      embedState, effectivePayoff, Finset.mul_sum, mul_assoc] using he'
  · simp only [if_neg hk, Finset.sum_const_zero]

def idealOutput (i : I) (o : O i) (a : A i) (J : Finset K)
    (target : ∀ k, (E k).OpponentAction i → ℝ) : ℝ :=
  ∑ k, if k ∈ J then q k * FeedbackOutputLaw.mass (E k) (output k) *
    ∑ c, target k c * effectivePayoff E S g V k i o a c else 0

def outputErrorBound (i : I) (J : Finset K) (target : ∀ k, (E k).OpponentAction i → ℝ)
    (G : K → ℝ) : ℝ :=
  ∑ k, if k ∈ J then 2 * q k * FeedbackOutputLaw.mass (E k) (output k) * G k *
    tv (FeedbackOutputLaw.law (E k) (output k) (hmass k)
      (componentStrategy E original output S g V hinj q hq σ k) i) (target k) else 0

include houtput hprivate in
theorem outputNumerator_error (i : I) (o : O i) (a : A i) (J : Finset K)
    (hJ : ∀ k b, outputState E original output ⟨k,b⟩ i = .inl o ↔ k ∈ J)
    (target : ∀ k, (E k).OpponentAction i → ℝ) (G : K → ℝ)
    (hG : ∀ k c, |effectivePayoff E S g V k i o a c| ≤ G k) :
    |outputNumerator E original output S g V hinj q hq σ i o a -
      idealOutput E output S g V q i o a J target| ≤
      outputErrorBound E original output S g V hinj q hq σ hmass i J target G := by
  rw [outputNumerator_eq_laws E original output S g V hinj q hq σ houtput hprivate hmass i o a J hJ]
  unfold idealOutput outputErrorBound
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k ∈ J
  · simp only [if_pos hk, ← mul_sub, abs_mul]
    rw [abs_of_nonneg (q.nonneg k), abs_of_pos (hmass k)]
    have he := mul_le_mul_of_nonneg_left
      (FeedbackOutputLaw.payoff_expectation_tv
        (FeedbackOutputLaw.law (E k) (output k) (hmass k)
          (componentStrategy E original output S g V hinj q hq σ k) i)
        (target k) (effectivePayoff E S g V k i o a) (G k) (hG k))
      (mul_nonneg (q.nonneg k) (hmass k).le)
    convert he using 1 <;> ring
  · simp [hk]

include houtput hprivate in
theorem good_numerator_error (i : I) (o : O i) (ho : o ∈ S i) (a : A i)
    (J : Finset K) (hJ : ∀ k b, outputState E original output ⟨k,b⟩ i = .inl o ↔ k ∈ J)
    (target : ∀ k, (E k).OpponentAction i → ℝ) (G : ℝ) (hG : 0 ≤ G)
    (hg : ∀ a, |g i a| ≤ G) :
    |(game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a -
      originalNumerator E original output S g V hinj q hq σ i o a -
      idealOutput E output S g V q i o a J target| ≤
      residualMass E original output q * G +
      outputErrorBound E original output S g V hinj q hq σ hmass i J target (fun _ => G) := by
  have hr := good_numerator_approximation E original output S g V hinj q hq σ
    houtput hprivate i o ho a G hG hg
  have he := outputNumerator_error E original output S g V hinj q hq σ houtput hprivate
    hmass i o a J hJ target (fun _ => G) (by intro k c; simp only [effectivePayoff,if_pos ho]; exact hg _)
  have ha := abs_add_le
    ((game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a -
      originalNumerator E original output S g V hinj q hq σ i o a -
      outputNumerator E original output S g V hinj q hq σ i o a)
    (outputNumerator E original output S g V hinj q hq σ i o a -
      idealOutput E output S g V q i o a J target)
  convert ha.trans (add_le_add hr he) using 1
  congr 1
  ring

include houtput hprivate in
theorem bad_numerator_error (i : I) (o : O i) (ho : o ∉ S i) (a : A i)
    (J : Finset K) (hJ : ∀ k b, outputState E original output ⟨k,b⟩ i = .inl o ↔ k ∈ J)
    (target : ∀ k, (E k).OpponentAction i → ℝ) (G : K → ℝ)
    (hG : ∀ k c, |V k i ((E k).insertAction i a c)| ≤ G k) :
    |(game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a -
      idealOutput E output S g V q i o a J target| ≤
      outputErrorBound E original output S g V hinj q hq σ hmass i J target G := by
  rw [bad_numerator_eq_output E original output S g V hinj q hq σ houtput hprivate i o ho a]
  exact outputNumerator_error E original output S g V hinj q hq σ houtput hprivate
    hmass i o a J hJ target G (by intro k c; simpa only [effectivePayoff,if_neg ho] using hG k c)

end KM.FeedbackMergedPayoff
