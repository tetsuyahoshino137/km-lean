import KM.TotalVariation

noncomputable section
namespace KM
open scoped BigOperators
local instance finiteBlockPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Summing an embedded finite block counts every point in that block once. -/
theorem sum_on_injective_range {X Y : Type*} [Fintype X] [Fintype Y]
    (f : Y → X) (hf : Function.Injective f) (p : X → ℝ) :
    (∑ x, if x ∈ Set.range f then p x else 0) = ∑ y, p (f y) := by
  classical
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun x => x ∈ Set.range f) = Finset.univ.image f := by
    ext x
    simp
  rw [hs,Finset.sum_image hf.injOn]

/-- Exact mass left outside two disjoint embedded finite blocks. -/
theorem residual_mass_eq {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : X → ℝ) (hp : IsProbability p) (f : Y → X) (g : Z → X)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ y z, f y ≠ g z) :
    (∑ x, if x ∉ Set.range f ∧ x ∉ Set.range g then p x else 0) =
      1-(∑ y, p (f y))-(∑ z, p (g z)) := by
  classical
  have he (x : X) : p x =
      (if x ∈ Set.range f then p x else 0)+(if x ∈ Set.range g then p x else 0)+
        (if x ∉ Set.range f ∧ x ∉ Set.range g then p x else 0) := by
    by_cases hxf : x ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hxf
      have hxg : f y ∉ Set.range g := by rintro ⟨z,hz⟩; exact hfg y z hz.symm
      simp [hxg]
    · by_cases hxg : x ∈ Set.range g <;> simp [hxf,hxg]
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun x _ => he x)
  rw [hp.2,Finset.sum_add_distrib,Finset.sum_add_distrib,
    sum_on_injective_range f hf,sum_on_injective_range g hg] at hs
  linarith

#print axioms residual_mass_eq
end KM
