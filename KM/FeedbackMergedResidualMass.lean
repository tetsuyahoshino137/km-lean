import KM.FeedbackMergedOutputError
import KM.FiniteIndicatorSums

/-! Every remaining state contributes to the exact residual mass; its
linear behavior under merging is derived from the actual finite prior. -/
set_option maxHeartbeats 500000
noncomputable section
namespace KM.FeedbackMergedPayoff
open scoped BigOperators
open FiniteComponentMerge
variable {I K : Type} [Fintype I] [Fintype K]
  {A O : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]
  (E : K → Elaboration I A) [∀ k i, Fintype ((E k).Types i)]
  (original : ∀ k i, O i → (E k).Types i)
  {B : K → Type} [∀ k, Fintype (B k)] (output : ∀ k, B k → (E k).State)
  (hinj : ∀ k i, Function.Injective (original k i))
  (houtput : ∀ k, Function.Injective (output k))
  (hprivate : ∀ k b, ∃ i, output k b i ∉ Set.range (original k i))
local instance mergedResidualIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergedResidualPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def componentResidualMass (k : K) : ℝ :=
  ∑ t : (E k).State, if t ∉ Set.range (componentOriginalState E original k) ∧
    t ∉ Set.range (output k) then (E k).prior t else 0

include hinj in
theorem componentOriginalState_injective (k : K) :
    Function.Injective (componentOriginalState E original k) := by
  intro o p he
  funext i
  exact hinj k i (congrFun he i)

include hprivate in
theorem component_output_ne_original (k : K) (b : B k) (o : ∀ i, O i) :
    output k b ≠ componentOriginalState E original k o := by
  intro he
  obtain ⟨i,hi⟩ := hprivate k b
  exact hi ⟨o i,(congrFun he i).symm⟩

include hinj houtput hprivate in
theorem componentResidualMass_eq (k : K) :
    componentResidualMass E original output k =
      1 - (∑ o : ∀ i, O i, (E k).prior (componentOriginalState E original k o)) -
        ∑ b, (E k).prior (output k b) := by
  have he := KM.residual_mass_eq (E k).prior.mass ⟨(E k).prior.nonneg,(E k).prior.finite_total⟩
    (componentOriginalState E original k) (output k)
    (componentOriginalState_injective E original hinj k) (houtput k)
    (fun o b => Ne.symm (component_output_ne_original E original output hprivate k b o))
  simpa only [componentResidualMass,ite_to_classical] using he

include hinj houtput hprivate in
theorem residualMass_mixture (q : DiscreteProb K) :
    residualMass E original output q = ∑ k, q k * componentResidualMass E original output k := by
  have he := KM.residual_mass_eq (prior E original q).mass
    ⟨(prior E original q).nonneg,(prior E original q).finite_total⟩
    (FiniteComponentMerge.originalState E original) (outputState E original output)
    (originalState_injective E original) (outputState_injective E original output houtput hprivate)
    (fun o b => Ne.symm (output_ne_original E original output hprivate b o))
  have he' : residualMass E original output q =
      1 - (∑ o : ∀ i, O i, prior E original q (FiniteComponentMerge.originalState E original o)) -
        ∑ b : OutputAtom (B := B), prior E original q (outputState E original output b) := by
    simpa only [residualMass,ite_to_classical] using he
  rw [he']
  have ho : (∑ o : ∀ i, O i, prior E original q (FiniteComponentMerge.originalState E original o)) =
      ∑ k, q k * ∑ o : ∀ i, O i, (E k).prior (componentOriginalState E original k o) := by
    simp_rw [prior_at_original_state E original hinj]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hb : (∑ b : OutputAtom (B := B), prior E original q (outputState E original output b)) =
      ∑ k, q k * ∑ b, (E k).prior (output k b) := by
    rw [Fintype.sum_sigma]
    simp_rw [output_prior E original output hprivate q]
    simp only [Finset.mul_sum]
  rw [ho,hb]
  simp_rw [componentResidualMass_eq E original output hinj houtput hprivate, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,q.finite_total]

include hinj houtput hprivate in
theorem residualMass_of_raw (θ : DiscreteProb K) (W : K → ℝ) (hW : ∀ k, 0 < W k)
    (aux : K → ℝ) (hr : ∀ k, componentResidualMass E original output k = aux k / W k) :
    residualMass E original output (normalizedWeights θ W hW) =
      (∑ k, θ k * aux k) / rawNormalizer θ W := by
  rw [residualMass_mixture E original output hinj houtput hprivate]
  simp_rw [hr,normalized_raw_factor]
  rw [Finset.sum_div]

include hinj houtput hprivate in
theorem residual_rawMass_lt (θ : DiscreteProb K) (W : K → ℝ) (hW : ∀ k, 0 < W k)
    (aux : K → ℝ) (hr : ∀ k, componentResidualMass E original output k = aux k / W k)
    (τ : ℝ) (hτ : (∑ k, θ k * aux k) < τ) :
    rawNormalizer θ W * residualMass E original output (normalizedWeights θ W hW) < τ := by
  rw [residualMass_of_raw E original output hinj houtput hprivate θ W hW aux hr]
  have he : rawNormalizer θ W * ((∑ k, θ k * aux k) / rawNormalizer θ W) = ∑ k, θ k * aux k := by
    field_simp [(rawNormalizer_pos θ W hW).ne']
  rwa [he]

end KM.FeedbackMergedPayoff
