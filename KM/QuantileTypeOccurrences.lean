import KM.QuantileExtensionConstruction

/-! Exactly which added atoms contain each flag and each final output type. -/
noncomputable section
namespace KM.TrimFreshTypes
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
  {T : I → Type} [∀ i, Fintype (T i)] {X : Type} [Fintype X]
  (o : X → ∀ i, E.Types i ⊕ T i)

theorem observe_eq_new_iff (x : X) (i : I) (h : Fresh E o i) :
    observe E o x i=.inr h ↔ o x i=.inr h.val := by
  constructor
  · intro hh
    rw [← forget_observe E o x i, hh]
    rfl
  · exact observe_new E o x i h
end KM.TrimFreshTypes

namespace KM.QuantileExtension
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
local instance quantileOccurrenceIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileOccurrencePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (R C : I) (recipient : E.Types R) {Θ K : ℕ} (source : Fin K → E.Types C)

theorem flag_occurrence (x : Extra R Θ K) (m : Fin Θ) (l : Fin K) :
    observation E R C recipient source x R=flagType E R C recipient source m l ↔
      match x with
      | .inl (n,k) => n=m ∧ k=l
      | .inr (.inl (n,k,_)) => n=m ∧ k=l
      | _ => False := by
  change TrimFreshTypes.observe E _ x R=.inr _ ↔ _
  rw [TrimFreshTypes.observe_eq_new_iff]
  rcases x with ⟨n,k⟩ | (⟨n,k,j⟩ | (⟨n,j⟩ | n))
  · simp [rawObserve, flagTag]
  · simp [rawObserve, flagTag]
  · simp [rawObserve, Ne.symm j.property, flagTag, fillerTag]
  · simp [rawObserve]

theorem final_occurrence (x : Extra R Θ K) (m : Fin Θ) (h : Opponent R) :
    observation E R C recipient source x h.val=finalType E R C recipient source m h ↔
      match x with
      | .inl _ => False
      | .inr (.inl (n,_,j)) => n=m ∧ j=h
      | .inr (.inr (.inl (n,j))) => n=m ∧ j=h
      | .inr (.inr (.inr n)) => n=m := by
  change TrimFreshTypes.observe E _ x h.val=.inr _ ↔ _
  rw [TrimFreshTypes.observe_eq_new_iff]
  rcases x with ⟨n,k⟩ | (⟨n,k,j⟩ | (⟨n,j⟩ | n))
  · simp only [rawObserve, if_neg h.property]
    split_ifs <;> simp [finalTag, fillerTag]
  · by_cases hj : j=h
    · subst j
      simp [rawObserve, h.property, finalTag]
    · have hv : h.val ≠ j.val := fun he => hj (Subtype.ext he.symm)
      simp [rawObserve, h.property, hv, finalTag, fillerTag, hj]
  · by_cases hj : j=h
    · subst j
      simp [rawObserve, finalTag]
    · have hv : h.val ≠ j.val := fun he => hj (Subtype.ext he.symm)
      simp [rawObserve, hv, finalTag, fillerTag, hj]
  · simp [rawObserve, h.property, finalTag]

#print axioms final_occurrence
end KM.QuantileExtension
