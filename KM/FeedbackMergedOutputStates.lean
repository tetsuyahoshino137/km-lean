import KM.FiniteComponentMergeNormalization
import KM.FiniteBlockMass

/-! Actual embedded output labels for an arbitrary finite component family.
Only finite state data and embedding properties occur here. -/
noncomputable section
namespace KM.FeedbackMergedPayoff
open scoped BigOperators
open FiniteComponentMerge
variable {I K : Type} [Fintype I] [Fintype K]
  {A O : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]
  (E : K → Elaboration I A) [∀ k i, Fintype ((E k).Types i)]
  (original : ∀ k i, O i → (E k).Types i)
  {B : K → Type} [∀ k, Fintype (B k)] (output : ∀ k, B k → (E k).State)
local instance mergedOutputIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergedOutputPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev OutputAtom := Σ k, B k

def outputState (b : OutputAtom (B := B)) : FiniteComponentMerge.State E original :=
  embedState E original b.1 (output b.1 b.2)

variable (houtput : ∀ k, Function.Injective (output k))
  (hprivate : ∀ k b, ∃ i, output k b i ∉ Set.range (original k i))

include houtput hprivate in
theorem outputState_injective : Function.Injective (outputState E original output) := by
  rintro ⟨k,a⟩ ⟨l,b⟩ he
  obtain ⟨i,hi⟩ := hprivate l b
  have hk : k = l := embedState_eq_helper_atom_tag E original k l (output k a)
    (output l b) i hi he
  subst l
  have hs := embedState_injective E original k he
  have hb := houtput k hs
  exact congrArg (Sigma.mk k) hb

include hprivate in
theorem output_ne_original (b : OutputAtom (B := B)) (o : ∀ i, O i) :
    outputState E original output b ≠ FiniteComponentMerge.originalState E original o := by
  intro he
  obtain ⟨i,hi⟩ := hprivate b.1 b.2
  have hc := congrFun he i
  change embedType E original b.1 i (output b.1 b.2 i) = .inl (o i) at hc
  rw [show embedType E original b.1 i (output b.1 b.2 i) =
    .inr ⟨b.1,⟨output b.1 b.2 i,hi⟩⟩ from embedType_helper E original b.1 i
      ⟨output b.1 b.2 i,hi⟩] at hc
  exact Sum.noConfusion hc

theorem originalState_injective :
    Function.Injective (FiniteComponentMerge.originalState E original) := by
  intro o p he
  funext i
  exact Sum.inl.inj (congrFun he i)

include houtput hprivate in
theorem sum_partition (f : FiniteComponentMerge.State E original → ℝ) :
    (∑ t, f t) =
      (∑ o : ∀ i, O i, f (FiniteComponentMerge.originalState E original o)) +
      (∑ b : OutputAtom (B := B), f (outputState E original output b)) +
      ∑ t, if t ∉ Set.range (FiniteComponentMerge.originalState E original) ∧
        t ∉ Set.range (outputState E original output) then f t else 0 := by
  classical
  rw [← KM.sum_on_injective_range _ (originalState_injective E original),
    ← KM.sum_on_injective_range _ (outputState_injective E original output houtput hprivate),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ho : t ∈ Set.range (FiniteComponentMerge.originalState E original)
  · obtain ⟨o,rfl⟩ := ho
    have hb : FiniteComponentMerge.originalState E original o ∉
        Set.range (outputState E original output) := by
      rintro ⟨b,hb⟩
      exact output_ne_original E original output hprivate b o hb
    simp [hb]
  · by_cases hb : t ∈ Set.range (outputState E original output) <;> simp [ho,hb]

variable (q : DiscreteProb K)

include hprivate in
theorem output_prior (k : K) (b : B k) :
    prior E original q (outputState E original output ⟨k,b⟩) =
      q k * (E k).prior (output k b) := by
  obtain ⟨i,hi⟩ := hprivate k b
  exact prior_at_helper_atom E original q k (output k b) i hi

include hprivate in
theorem output_weighted_sum (k : K) (f : FiniteComponentMerge.State E original → ℝ) :
    (∑ b : B k, prior E original q (outputState E original output ⟨k,b⟩) *
      f (outputState E original output ⟨k,b⟩)) =
      q k * ∑ b : B k, (E k).prior (output k b) * f (outputState E original output ⟨k,b⟩) := by
  simp_rw [output_prior E original output hprivate q]
  simp only [Finset.mul_sum, mul_assoc]

/-- Membership and conditional expectations keep the whole opponent profile. -/
theorem output_original_type_iff (hinj : ∀ k i, Function.Injective (original k i))
    (k : K) (b : B k) (i : I) (o : O i) :
    outputState E original output ⟨k,b⟩ i = .inl o ↔
      output k b i = original k i o := by
  change embedType E original k i (output k b i) = .inl o ↔ _
  rw [← embedType_original E original hinj k i o]
  exact (embedType_injective E original k i).eq_iff

end KM.FeedbackMergedPayoff
