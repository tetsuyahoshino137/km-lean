import KM.FeedbackMergedResidualMass
import KM.FeedbackMergedOriginalNumerator

/-! Uniform scalar bounds obtained from the actual output TV errors and
actual residual probability. Final actuator instances supply these TV bounds. -/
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
local instance mergedUniformIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergedUniformKDecidableEq : DecidableEq K := Classical.decEq K
local instance mergedUniformPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable (σ : (game E original output S g V hinj q hq).Strategy)
  (houtput : ∀ k, Function.Injective (output k))
  (hprivate : ∀ k b, ∃ i, output k b i ∉ Set.range (original k i))
  (hmass : ∀ k, 0 < FeedbackOutputLaw.mass (E k) (output k))

def selectedOutputMass (J : Finset K) : ℝ :=
  ∑ k, if k ∈ J then q k * FeedbackOutputLaw.mass (E k) (output k) else 0

theorem outputErrorBound_le (i : I) (J : Finset K)
    (target : ∀ k, (E k).OpponentAction i → ℝ) (G α : ℝ) (hG : 0 ≤ G)
    (htv : ∀ k ∈ J, tv (FeedbackOutputLaw.law (E k) (output k) (hmass k)
      (componentStrategy E original output S g V hinj q hq σ k) i) (target k) ≤ α) :
    outputErrorBound E original output S g V hinj q hq σ hmass i J target (fun _ => G) ≤
      2 * G * α * selectedOutputMass E output q J := by
  unfold outputErrorBound selectedOutputMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k ∈ J
  · simp only [if_pos hk]
    have he := mul_le_mul_of_nonneg_left (htv k hk)
      (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (q.nonneg k)) (hmass k).le) hG)
    convert he using 1 <;> ring
  · simp [hk]

include houtput hprivate in
theorem good_numerator_uniform_error (i : I) (o : O i) (ho : o ∈ S i) (a : A i)
    (J : Finset K) (hJ : ∀ k b, outputState E original output ⟨k,b⟩ i = .inl o ↔ k ∈ J)
    (target : ∀ k, (E k).OpponentAction i → ℝ) (G α : ℝ) (hG : 0 ≤ G)
    (hg : ∀ a, |g i a| ≤ G)
    (htv : ∀ k ∈ J, tv (FeedbackOutputLaw.law (E k) (output k) (hmass k)
      (componentStrategy E original output S g V hinj q hq σ k) i) (target k) ≤ α) :
    |(game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a -
      originalNumerator E original output S g V hinj q hq σ i o a -
      idealOutput E output S g V q i o a J target| ≤
      residualMass E original output q * G + 2 * G * α * selectedOutputMass E output q J :=
  (good_numerator_error E original output S g V hinj q hq σ houtput hprivate hmass
    i o ho a J hJ target G hG hg).trans
      (add_le_add_left (outputErrorBound_le E original output S g V hinj q hq σ hmass
        i J target G α hG htv) _)

include houtput hprivate in
theorem bad_numerator_uniform_error (i : I) (o : O i) (ho : o ∉ S i) (a : A i)
    (J : Finset K) (hJ : ∀ k b, outputState E original output ⟨k,b⟩ i = .inl o ↔ k ∈ J)
    (target : ∀ k, (E k).OpponentAction i → ℝ) (G α : ℝ) (hG : 0 ≤ G)
    (hv : ∀ k c, |V k i ((E k).insertAction i a c)| ≤ G)
    (htv : ∀ k ∈ J, tv (FeedbackOutputLaw.law (E k) (output k) (hmass k)
      (componentStrategy E original output S g V hinj q hq σ k) i) (target k) ≤ α) :
    |(game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a -
      idealOutput E output S g V q i o a J target| ≤
      2 * G * α * selectedOutputMass E output q J :=
  (bad_numerator_error E original output S g V hinj q hq σ houtput hprivate hmass
    i o ho a J hJ target (fun _ => G) hv).trans
      (outputErrorBound_le E original output S g V hinj q hq σ hmass i J target G α hG htv)

/-- Scale the proven normalized estimate back to the raw common prior.
Here Z is its actual normalizer; all inputs are numeric bounds on actual masses. -/
theorem scale_numerator_error {n ideal resid mass G α Z τ P : ℝ}
    (hZ : 0 ≤ Z) (hG : 0 ≤ G) (hα : 0 ≤ α)
    (herr : |n-ideal| ≤ resid*G+2*G*α*mass)
    (hr : Z*resid ≤ τ) (hm : Z*mass ≤ P) :
    |Z*n-Z*ideal| ≤ G*(τ+2*P*α) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hZ]
  have he := mul_le_mul_of_nonneg_left herr hZ
  have he1 := mul_le_mul_of_nonneg_right hr hG
  have he2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*G*α by positivity)
  nlinarith


include houtput hprivate in
/-- Raw good-type approximation derived from the actual payoff table and
actual masses, with the retained original term identified exactly. -/
theorem raw_good_numerator_error (p : DiscreteProb (∀ i, O i)) (Z : ℝ) (hZ : 0 < Z)
    (hp : ∀ t, prior E original q (FiniteComponentMerge.originalState E original t) = p t / Z)
    (i : I) (o : O i) (ho : o ∈ S i) (a : A i)
    (J : Finset K) (hJ : ∀ k b, outputState E original output ⟨k,b⟩ i = .inl o ↔ k ∈ J)
    (target : ∀ k, (E k).OpponentAction i → ℝ) (G α τ P : ℝ)
    (hG : 0 ≤ G) (hα : 0 ≤ α) (hg : ∀ a, |g i a| ≤ G)
    (htv : ∀ k ∈ J, tv (FeedbackOutputLaw.law (E k) (output k) (hmass k)
      (componentStrategy E original output S g V hinj q hq σ k) i) (target k) ≤ α)
    (hr : Z * residualMass E original output q ≤ τ)
    (hm : Z * selectedOutputMass E output q J ≤ P) :
    |Z * (game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a -
      (baseNumerator p (originalBehavior E original output S g V hinj q hq σ) g i o a +
        Z * idealOutput E output S g V q i o a J target)| ≤ G * (τ + 2 * P * α) := by
  have he := good_numerator_uniform_error E original output S g V hinj q hq σ
    houtput hprivate hmass i o ho a J hJ target G α hG hg htv
  have he' : |(game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a -
      (originalNumerator E original output S g V hinj q hq σ i o a +
        idealOutput E output S g V q i o a J target)| ≤
      residualMass E original output q * G + 2 * G * α * selectedOutputMass E output q J := by
    convert he using 1
    congr 1
    ring
  have hs := scale_numerator_error hZ.le hG hα he' hr hm
  rw [mul_add, originalNumerator_good_scaled E original output S g V hinj q hq σ
    p Z hZ.ne' hp i o ho a] at hs
  exact hs

include houtput hprivate in
/-- Bad-type errors have no residual-state contribution. -/
theorem raw_bad_numerator_error (Z : ℝ) (hZ : 0 ≤ Z)
    (i : I) (o : O i) (ho : o ∉ S i) (a : A i)
    (J : Finset K) (hJ : ∀ k b, outputState E original output ⟨k,b⟩ i = .inl o ↔ k ∈ J)
    (target : ∀ k, (E k).OpponentAction i → ℝ) (G α P : ℝ)
    (hG : 0 ≤ G) (hα : 0 ≤ α)
    (hv : ∀ k c, |V k i ((E k).insertAction i a c)| ≤ G)
    (htv : ∀ k ∈ J, tv (FeedbackOutputLaw.law (E k) (output k) (hmass k)
      (componentStrategy E original output S g V hinj q hq σ k) i) (target k) ≤ α)
    (hm : Z * selectedOutputMass E output q J ≤ P) :
    |Z * (game E original output S g V hinj q hq).expectedPayoffNumerator σ i (.inl o) a -
      Z * idealOutput E output S g V q i o a J target| ≤ 2 * G * P * α := by
  have he := bad_numerator_uniform_error E original output S g V hinj q hq σ
    houtput hprivate hmass i o ho a J hJ target G α hG hv htv
  rw [← mul_sub,abs_mul,abs_of_nonneg hZ]
  have hs := (mul_le_mul_of_nonneg_left he hZ).trans
    (show Z*(2*G*α*selectedOutputMass E output q J) ≤ 2*G*P*α from by
      have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*G*α by positivity)
      convert h using 1 <;> ring)
  exact hs

end KM.FeedbackMergedPayoff
