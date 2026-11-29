import KM.V3.MainTargets

noncomputable section

open MeasureTheory
open Classical

namespace KM.V3

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

private def rowSubspace (i : I) (a b : A i) : Submodule ℝ (BaseGame I A) where
  carrier := {g | ∀ p : ActionProfile I A,
    g i (Function.update p i a) = g i (Function.update p i b)}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro g h hg hh p
    exact congrArg₂ (· + ·) (hg p) (hh p)
  smul_mem' := by
    intro c g hg p
    exact congrArg (c * ·) (hg p)

private theorem rowSubspace_ne_top [∀ i, Nonempty (A i)] (i : I) (a b : A i)
    (hne : a ≠ b) : rowSubspace i a b ≠ ⊤ := by
  let p : ActionProfile I A := fun j => Classical.choice (inferInstance : Nonempty (A j))
  let g : BaseGame I A := fun _ x => if x i = a then 1 else 0
  intro heq
  have hmem : g ∈ rowSubspace i a b := heq ▸ Submodule.mem_top
  have h := hmem p
  simp [g, Function.update_self, hne.symm] at h

/-- Lemma 1. Each pair of distinct rows defines a proper linear subspace. -/
theorem nullStatement_proved [∀ i, Nonempty (A i)] : NullStatement (I := I) (A := A) := by
  classical
  unfold NullStatement
  let U : Set (BaseGame I A) := ⋃ (i : I) (a : A i) (b : {b : A i // a ≠ b}),
    (rowSubspace i a b.val : Set (BaseGame I A))
  have hsub : exceptionalGames (I := I) (A := A) ⊆ U := by
    rintro g ⟨i, a, b, hne, hrow⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨⟨b, hne⟩, hrow⟩⟩⟩
  apply measure_mono_null hsub
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro a
  apply measure_iUnion_null
  intro b
  exact Measure.addHaar_submodule volume (rowSubspace i a b.val)
    (rowSubspace_ne_top i a b.val b.property)

end KM.V3
