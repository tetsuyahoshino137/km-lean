import KM.FeedbackMergedUniformError

/-! Exact conversion of the actual merged output terms to raw block masses. -/
noncomputable section
namespace KM.FeedbackMergedPayoff
open scoped BigOperators
open FiniteComponentMerge
variable {I K : Type} [Fintype I] [Fintype K]
  {A O : I → Type} [∀ i, Fintype (A i)]
  (E : K → Elaboration I A)
  {B : K → Type} [∀ k, Fintype (B k)] (output : ∀ k, B k → (E k).State)
  (S : ∀ i, Set (O i)) (g : BaseGame I A) (V : K → I → ActionProfile I A → ℝ)
  (θ : DiscreteProb K) (hθ : ∀ k, 0 < θ k) (W : K → ℝ) (hW : ∀ k, 0 < W k)
  (physical : K → ℝ)
  (hmass : ∀ k, FeedbackOutputLaw.mass (E k) (output k) = (physical k / θ k) / W k)
local instance mergedRawIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergedRawKDecidableEq : DecidableEq K := Classical.decEq K
local instance mergedRawPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

include hθ hmass in
theorem scaled_output_mass (k : K) :
    rawNormalizer θ W * (normalizedWeights θ W hW k * FeedbackOutputLaw.mass (E k) (output k)) =
      physical k := by
  rw [hmass, normalized_requested_output θ hθ W hW]
  field_simp [(rawNormalizer_pos θ W hW).ne']

include hθ hmass in
theorem scaled_selectedOutputMass (J : Finset K) :
    rawNormalizer θ W * selectedOutputMass E output (normalizedWeights θ W hW) J =
      ∑ k, if k ∈ J then physical k else 0 := by
  unfold selectedOutputMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ∈ J
  · simp only [if_pos hk]
    exact scaled_output_mass E output θ hθ W hW physical hmass k
  · simp [hk]

include hθ hmass in
theorem scaled_idealOutput (i : I) (o : O i) (a : A i) (J : Finset K)
    (target : ∀ k, (E k).OpponentAction i → ℝ) :
    rawNormalizer θ W * idealOutput E output S g V (normalizedWeights θ W hW) i o a J target =
      ∑ k, if k ∈ J then physical k * ∑ c, target k c * effectivePayoff E S g V k i o a c else 0 := by
  unfold idealOutput
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ∈ J
  · simp only [if_pos hk]
    rw [← mul_assoc, scaled_output_mass E output θ hθ W hW physical hmass k]
  · simp [hk]

end KM.FeedbackMergedPayoff
