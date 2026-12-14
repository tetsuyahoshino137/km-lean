import KM.Nested.Main
import KM.V3.CorollaryTargets
import KM.V3.ProductMarginal

noncomputable section

namespace KM.Nested

open KM.V3

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- The footnote: apply both robustness conditions to the same finite elaboration. -/
theorem finiteRobustDistributionUniqueStatement_proved :
    FiniteRobustDistributionUniqueStatement (I := I) (A := A) := by
  classical
  intro hI hA g hg μ μ' hμ hμ'
  by_contra hne
  have hdist : 0 < tv μ μ' := by
    by_contra! h
    apply hne
    funext a
    have habs := (coordinate_abs_sub_le_tv hμ.1 hμ'.1 a).trans h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)
  let ρ := tv μ μ' / 2
  have hρ : 0 < ρ := half_pos hdist
  obtain ⟨ε₁, hε₁, H₁⟩ := hμ.2 (ρ / 2) (half_pos hρ)
  obtain ⟨ε₂, hε₂, H₂⟩ := hμ'.2 (ρ / 2) (half_pos hρ)
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨E, hfin, hE, _, hdiam⟩ := KM.Nested.mainTheoremStatement_proved hI hA g hg ε hε ρ hρ
  obtain ⟨σ, hσ, hleft⟩ := H₁ ε hε (min_le_left ..) E hfin hE
  obtain ⟨σ', hσ', hright⟩ := H₂ ε hε (min_le_right ..) E hfin hE
  rw [tv_symm] at hleft
  have hmiddle := (E.tv_le_outcomeDiameter hσ hσ').trans_lt hdiam
  have htri₁ := tv_triangle μ (E.outcomeMass σ) μ'
  have htri₂ := tv_triangle (E.outcomeMass σ) (E.outcomeMass σ') μ'
  have htwice : 2 * ρ = tv μ μ' := by dsimp [ρ]; ring
  linarith

private theorem finiteRobustDistribution_of_robust {g : BaseGame I A} {μ : ActionProfile I A → ℝ}
    (h : RobustDistribution g μ) : FiniteRobustDistribution g μ := by
  refine ⟨h.1, ?_⟩
  intro δ hδ
  obtain ⟨εbar, hbar, H⟩ := h.2 δ hδ
  exact ⟨εbar, hbar, fun ε hε hεbar E _ hE => H ε hε hεbar E hE⟩

/-- Corollary 1, first sentence, by restriction to finite elaborations. -/
theorem robustDistributionUniqueStatement_proved :
    RobustDistributionUniqueStatement (I := I) (A := A) := by
  intro hI hA g hg μ μ' hμ hμ'
  exact finiteRobustDistributionUniqueStatement_proved hI hA g hg μ μ'
    (finiteRobustDistribution_of_robust hμ) (finiteRobustDistribution_of_robust hμ')

/-- Corollary 1, second sentence: recover each mixed action as a marginal. -/
theorem robustMixedProfileUniqueStatement_proved :
    RobustMixedProfileUniqueStatement (I := I) (A := A) := by
  intro hI hA g hg x x' hx hx' i a
  have hlaw := robustDistributionUniqueStatement_proved hI hA g hg
    (independentAction I A x).mass (independentAction I A x').mass hx hx'
  have hm : typeMarginal I (independentAction I A x) i a =
      typeMarginal I (independentAction I A x') i a := by
    classical
    exact congrArg (fun μ : ActionProfile I A → ℝ =>
      ∑' p : ActionProfile I A, if p i = a then μ p else 0) hlaw
  simpa only [independentAction_marginal] using hm

end KM.Nested
