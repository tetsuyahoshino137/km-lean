import KM.ChainOverlap

/-! Finite closed pasting, from actual closed sets and continuous formulas. -/

noncomputable section

namespace KM.Geometry

theorem finite_closed_pasting {ι X Y : Type*} [Finite ι]
    [TopologicalSpace X] [TopologicalSpace Y] (S : ι → Set X) (f : ι → X → Y)
    (hclosed : ∀ i, IsClosed (S i)) (hf : ∀ i, Continuous (f i))
    (hcover : ∀ x, ∃ i, x ∈ S i)
    (hagree : ∀ i j x, x ∈ S i → x ∈ S j → f i x = f j x) :
    ∃ g : X → Y, Continuous g ∧ ∀ i x, x ∈ S i → g x = f i x := by
  let selected : X → ι := fun x => (hcover x).choose
  have hselected : ∀ x, x ∈ S (selected x) := fun x => (hcover x).choose_spec
  let g : X → Y := fun x => f (selected x) x
  have heq : ∀ i x, x ∈ S i → g x = f i x :=
    fun i x hx => hagree (selected x) i x (hselected x) hx
  refine ⟨g, ?_, heq⟩
  apply (locallyFinite_of_finite S).continuous
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := hcover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · exact hclosed
  · intro i
    exact (hf i).continuousOn.congr (fun x hx => heq i x hx)

#print axioms finite_closed_pasting

end KM.Geometry
