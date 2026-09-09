import KM.TrimFreshTypes

/-! Quantile flags and all opponent final types share one label. The state
layout is independent of action values and contains no extra strategic players. -/
noncomputable section
namespace KM.QuantileExtension
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
local instance quantileLayoutIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileLayoutPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Opponent (R : I) := {i : I // i ≠ R}
abbrev Extra (R : I) (Θ K : ℕ) : Type :=
  (Fin Θ × Fin K) ⊕ ((Fin Θ × Fin K × Opponent R) ⊕ ((Fin Θ × Opponent R) ⊕ Fin Θ))
abbrev Tag (R : I) (Θ K : ℕ) : Type := (Fin Θ × Fin K) ⊕ (Fin Θ ⊕ Extra R Θ K)

def flagState {R : I} {Θ K : ℕ} (m : Fin Θ) (l : Fin K) : Extra R Θ K := .inl (m,l)
def scoreState {R : I} {Θ K : ℕ} (m : Fin Θ) (l : Fin K) (h : Opponent R) : Extra R Θ K := .inr (.inl (m,l,h))
def constantState {R : I} {Θ K : ℕ} (m : Fin Θ) (h : Opponent R) : Extra R Θ K := .inr (.inr (.inl (m,h)))
def outputState {R : I} {Θ K : ℕ} (m : Fin Θ) : Extra R Θ K := .inr (.inr (.inr m))
def flagTag {R : I} {Θ K : ℕ} (m : Fin Θ) (l : Fin K) : Tag R Θ K := .inl (m,l)
def finalTag {R : I} {Θ K : ℕ} (m : Fin Θ) : Tag R Θ K := .inr (.inl m)
def fillerTag {R : I} {Θ K : ℕ} (x : Extra R Θ K) : Tag R Θ K := .inr (.inr x)

variable (R C : I) (recipient : E.Types R) {Θ K : ℕ} (source : Fin K → E.Types C)

def rawObserve : Extra R Θ K → ∀ i, E.Types i ⊕ Tag R Θ K
  | .inl (m,l), i =>
      if i=R then .inr (flagTag m l)
      else if h : i=C then .inl (h.symm ▸ source l)
      else .inr (fillerTag (flagState m l))
  | .inr (.inl (m,l,j)), i =>
      if i=R then .inr (flagTag m l)
      else if i=j.val then .inr (finalTag m)
      else .inr (fillerTag (scoreState m l j))
  | .inr (.inr (.inl (m,j))), i =>
      if i=j.val then .inr (finalTag m) else .inr (fillerTag (constantState m j))
  | .inr (.inr (.inr m)), i =>
      if h : i=R then .inl (h.symm ▸ recipient) else .inr (finalTag m)

@[simp] theorem flag_R (m : Fin Θ) (l : Fin K) :
    rawObserve E R C recipient source (flagState m l) R=.inr (flagTag m l) := by
  simp [rawObserve, flagState]

@[simp] theorem flag_C (hRC : R ≠ C) (m : Fin Θ) (l : Fin K) :
    rawObserve E R C recipient source (flagState m l) C=.inl (source l) := by
  simp [rawObserve, flagState, Ne.symm hRC]

@[simp] theorem score_R (m : Fin Θ) (l : Fin K) (h : Opponent R) :
    rawObserve E R C recipient source (scoreState m l h) R=.inr (flagTag m l) := by
  simp [rawObserve, scoreState]

@[simp] theorem score_owner (m : Fin Θ) (l : Fin K) (h : Opponent R) :
    rawObserve E R C recipient source (scoreState m l h) h.val=.inr (finalTag m) := by
  simp [rawObserve, scoreState, h.property]

@[simp] theorem constant_R (m : Fin Θ) (h : Opponent R) :
    rawObserve E R C recipient source (constantState m h) R=.inr (fillerTag (constantState m h)) := by
  simp [rawObserve, constantState, Ne.symm h.property]

@[simp] theorem constant_owner (m : Fin Θ) (h : Opponent R) :
    rawObserve E R C recipient source (constantState m h) h.val=.inr (finalTag m) := by
  simp [rawObserve, constantState]

@[simp] theorem output_R (m : Fin Θ) :
    rawObserve E R C recipient source (outputState m) R=.inl recipient := by
  simp [rawObserve, outputState]

@[simp] theorem output_opponent (m : Fin Θ) (h : Opponent R) :
    rawObserve E R C recipient source (outputState m) h.val=.inr (finalTag m) := by
  simp [rawObserve, outputState, h.property]

theorem fresh_at_each_atom (hRC : R ≠ C) :
    ∀ x : Extra R Θ K, ∃ (i : I) (h : Tag R Θ K), rawObserve E R C recipient source x i=.inr h := by
  rintro (⟨m,l⟩ | (⟨m,l,j⟩ | (⟨m,j⟩ | m)))
  · exact ⟨R, flagTag m l, flag_R E R C recipient source m l⟩
  · exact ⟨R, flagTag m l, score_R E R C recipient source m l j⟩
  · exact ⟨j.val, finalTag m, constant_owner E R C recipient source m j⟩
  · exact ⟨C, finalTag m, output_opponent E R C recipient source m ⟨C,Ne.symm hRC⟩⟩

theorem filler_unique (x y : Extra R Θ K) (i : I)
    (hi : rawObserve E R C recipient source x i=.inr (fillerTag y)) : x=y := by
  rcases x with ⟨m,l⟩ | (⟨m,l,j⟩ | (⟨m,j⟩ | m)) <;>
    simp only [rawObserve] at hi <;> split_ifs at hi <;>
    simp_all [flagTag, finalTag, fillerTag, flagState, scoreState, constantState, outputState]

/-- Final read states with different active opponents are distinct, even
when their flags and label are identical. -/
theorem score_injective_owner (m : Fin Θ) (l : Fin K) (j k : Opponent R)
    (he : rawObserve E R C recipient source (scoreState m l j)=
      rawObserve E R C recipient source (scoreState m l k)) : j=k := by
  by_contra hjk
  have hneq : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
  have hh := congrFun he j.val
  rw [score_owner] at hh
  simp [rawObserve, scoreState, j.property, hneq, finalTag, fillerTag] at hh

theorem flag_ne_score (m n : Fin Θ) (l k : Fin K) (j : Opponent R) :
    rawObserve E R C recipient source (flagState m l) ≠
      rawObserve E R C recipient source (scoreState n k j) := by
  intro he
  have hh := congrFun he j.val
  rw [score_owner] at hh
  simp only [rawObserve, flagState, if_neg j.property] at hh
  split_ifs at hh <;> simp_all [flagTag, finalTag, fillerTag]

include R C in
theorem rawObserve_injective (hRC : R ≠ C) : Function.Injective (rawObserve E R C recipient (Θ := Θ) source) := by
  intro x y he
  have hR := congrFun he R
  rcases x with ⟨m,l⟩ | (⟨m,l,j⟩ | (⟨m,j⟩ | m)) <;>
    rcases y with ⟨n,k⟩ | (⟨n,k,h⟩ | (⟨n,h⟩ | n))
  · have hh : m=n ∧ l=k := by simpa [rawObserve, flagTag] using hR
    rcases hh with ⟨rfl,rfl⟩
    rfl
  · exact (flag_ne_score E R C recipient source m n l k h he).elim
  · simp [rawObserve, Ne.symm h.property, flagTag, fillerTag] at hR
  · simp [rawObserve] at hR
  · exact (flag_ne_score E R C recipient source n m k l j he.symm).elim
  · have hh : m=n ∧ l=k := by simpa [rawObserve, flagTag] using hR
    rcases hh with ⟨rfl,rfl⟩
    have hj := score_injective_owner E R C recipient source m l j h he
    subst h
    rfl
  · simp [rawObserve, Ne.symm h.property, flagTag, fillerTag] at hR
  · simp [rawObserve] at hR
  · simp [rawObserve, Ne.symm j.property, flagTag, fillerTag] at hR
  · simp [rawObserve, Ne.symm j.property, flagTag, fillerTag] at hR
  · simpa [rawObserve, Ne.symm j.property, Ne.symm h.property, fillerTag, constantState] using hR
  · simp [rawObserve, Ne.symm j.property] at hR
  · simp [rawObserve] at hR
  · simp [rawObserve] at hR
  · simp [rawObserve, Ne.symm h.property] at hR
  · have hh := congrFun he C
    have hmn : m=n := by simpa [rawObserve, Ne.symm hRC, finalTag] using hh
    subst n
    rfl

#print axioms rawObserve_injective
end KM.QuantileExtension
