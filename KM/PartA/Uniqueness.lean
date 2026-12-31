import KM.PartA.Completion

/-! # Corollary `cor:main_a`, for finite and for countable type spaces -/

noncomputable section
open Classical

namespace KM.PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- The argument only needs robustness against the elaboration in `thm:main_a`, which has a
finite type space. Take the smaller of the two bounds for each parameter. -/
theorem finiteStrictlyRobustUnique_of_main (hm : MainTheoremAStatement (A := A)) :
    FiniteStrictlyRobustUniqueStatement (A := A) := by
  intro hI hA g μ ν hμ hν
  by_contra hne
  have ht : 0 < tv μ ν := by
    by_contra! htv
    apply hne
    funext a
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((coordinate_abs_sub_le_tv hμ.1 hν.1 a).trans htv))
  let ρ := tv μ ν / 2
  have hρ : 0 < ρ := half_pos ht
  obtain ⟨ε₁, hε₁, η₁, hη₁, r₁⟩ := hμ.2 (ρ / 2) (half_pos hρ)
  obtain ⟨ε₂, hε₂, η₂, hη₂, r₂⟩ := hν.2 (ρ / 2) (half_pos hρ)
  have hε := lt_min hε₁ hε₂
  have hη := lt_min hη₁ hη₂
  obtain ⟨E, hfin, he, _, hd⟩ := hm hI hA g _ hε _ hη ρ hρ
  obtain ⟨σ, hσ, hσμ⟩ := r₁ _ hε (min_le_left _ _) _ hη (min_le_left _ _) E hfin he
  obtain ⟨τ, hτ, hτν⟩ := r₂ _ hε (min_le_right _ _) _ hη (min_le_right _ _) E hfin he
  have hστ := (E.tv_le_outcomeDiameter hσ hτ).trans_lt hd
  rw [tv_symm] at hσμ
  have hlt : tv μ ν < tv μ ν := calc
    tv μ ν ≤ tv μ (E.outcomeMass σ) + tv (E.outcomeMass σ) ν := tv_triangle _ _ _
    _ ≤ tv μ (E.outcomeMass σ) +
        (tv (E.outcomeMass σ) (E.outcomeMass τ) + tv (E.outcomeMass τ) ν) :=
      add_le_add le_rfl (tv_triangle _ _ _)
    _ < ρ / 2 + (ρ + ρ / 2) := add_lt_add_of_le_of_lt hσμ (add_lt_add_of_lt_of_le hστ hτν)
    _ = tv μ ν := by unfold ρ; ring
  exact lt_irrefl _ hlt

theorem StrictlyRobustDistribution.finite {g : BaseGame I A} {μ : ActionProfile I A → ℝ}
    (h : StrictlyRobustDistribution g μ) : FiniteStrictlyRobustDistribution g μ := by
  refine ⟨h.1, ?_⟩
  intro δ hδ
  obtain ⟨ε, hε, η, hη, hr⟩ := h.2 δ hδ
  exact ⟨ε, hε, η, hη, fun e he h₁ t ht h₂ E _ => hr e he h₁ t ht h₂ E⟩

/-- `cor:main_a`, for elaborations with finite type spaces. -/
theorem finiteStrictlyRobustUniqueStatement_proved :
    FiniteStrictlyRobustUniqueStatement (A := A) :=
  finiteStrictlyRobustUnique_of_main mainTheoremAStatement_proved

/-- `cor:main_a`, for elaborations with countable type spaces. These include the elaborations
with finite type spaces. -/
theorem strictlyRobustUniqueStatement_proved :
    StrictlyRobustUniqueStatement (A := A) := by
  intro hI hA g μ ν hμ hν
  exact finiteStrictlyRobustUniqueStatement_proved hI hA g μ ν hμ.finite hν.finite

end KM.PartA
