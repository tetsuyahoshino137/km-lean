import KM

/-!
# Theorem 1(b) and Corollary 1(b), written out

This file states the results of part (b) with the definitions of `KM/PartB/ReaderForm.lean`,
which follow the wording of the paper.  `Generic`, `Close`, `BNE`, `law`, `tvDist` and `Robust`
are defined there and are proved to agree with the definitions of the project.
In the theorems below, only the proofs refer to the theorems of the project.

`KM.Elaboration` allows countable type spaces.  The condition `∀ i, Finite (E.Types i)` says that
the type space of `E` is finite.
-/

noncomputable section
open Classical

namespace KM.ExpandedB

open KM.PartB.Reader

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- Theorem 1(b).  The elaboration has a finite type space, it has a BNE, and the supremum of the
distances between the outcomes of two of its BNEs is less than `ρ`. -/
theorem main_b (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (g : BaseGame I A) (hg : Generic g) :
    ∃ E : Elaboration I A, (∀ i, Finite (E.Types i)) ∧ Close g ε E ∧ (∃ σ, BNE E σ) ∧
      sSup {r : ℝ | ∃ σ τ, BNE E σ ∧ BNE E τ ∧ r = tvDist (law E σ) (law E τ)} < ρ := by
  obtain ⟨E, hF, hC, ⟨σ, hσ⟩, hD⟩ :=
    PartB.mainTheoremStatement_proved hI hA g ((generic_iff g).mp hg) ε hε ρ hρ
  refine ⟨E, hF, (close_iff g ε E).mpr hC, ⟨σ, (bne_iff E σ).mpr hσ⟩, ?_⟩
  have hset : {r : ℝ | ∃ σ τ, BNE E σ ∧ BNE E τ ∧ r = tvDist (law E σ) (law E τ)} =
      E.outcomeDistances := by
    ext r
    simp only [bne_iff, law_eq, tvDist_eq, Elaboration.outcomeDistances, Set.mem_setOf_eq]
  rw [hset]
  exact hD

/-- The same conclusion for each pair of BNEs. -/
theorem main_b_pairs (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (g : BaseGame I A) (hg : Generic g) :
    ∃ E : Elaboration I A, (∀ i, Finite (E.Types i)) ∧ Close g ε E ∧ (∃ σ, BNE E σ) ∧
      ∃ r : ℝ, r < ρ ∧ ∀ σ τ, BNE E σ → BNE E τ → tvDist (law E σ) (law E τ) ≤ r := by
  obtain ⟨E, hF, hC, ⟨σ, hσ⟩, hD⟩ :=
    PartB.mainTheoremStatement_proved hI hA g ((generic_iff g).mp hg) ε hε ρ hρ
  exact ⟨E, hF, (close_iff g ε E).mpr hC, ⟨σ, (bne_iff E σ).mpr hσ⟩, _, hD, fun σ τ h h' =>
    E.tv_le_outcomeDiameter ((bne_iff E σ).mp h) ((bne_iff E τ).mp h')⟩

/-- Corollary 1(b), for elaborations with finite type spaces.  At most one action distribution is
Kajii–Morris robust. -/
theorem corollary_b_finite (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (g : BaseGame I A) (hg : Generic g) (μ μ' : ActionProfile I A → ℝ)
    (h : Robust (fun E => ∀ i, Finite (E.Types i)) g μ)
    (h' : Robust (fun E => ∀ i, Finite (E.Types i)) g μ') : μ = μ' :=
  PartB.finiteRobustDistributionUniqueStatement_proved hI hA g ((generic_iff g).mp hg) μ μ'
    ((finite_robust_iff g μ).mp h) ((finite_robust_iff g μ').mp h')

/-- Corollary 1(b), for elaborations with countable type spaces. -/
theorem corollary_b_countable (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (g : BaseGame I A) (hg : Generic g) (μ μ' : ActionProfile I A → ℝ)
    (h : Robust (fun _ => True) g μ) (h' : Robust (fun _ => True) g μ') : μ = μ' :=
  PartB.robustDistributionUniqueStatement_proved hI hA g ((generic_iff g).mp hg) μ μ'
    ((robust_iff g μ).mp h) ((robust_iff g μ').mp h')

/-- At most one mixed action profile `x` is robust, in the sense that the action distribution
`∏ i, x i (a i)` that it induces is Kajii–Morris robust.  This is the version for elaborations with
finite type spaces. -/
theorem mixed_profile_b_finite (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (g : BaseGame I A) (hg : Generic g) (x x' : ∀ i, DiscreteProb (A i))
    (h : Robust (fun E => ∀ i, Finite (E.Types i)) g (fun a => ∏ i, x i (a i)))
    (h' : Robust (fun E => ∀ i, Finite (E.Types i)) g (fun a => ∏ i, x' i (a i)))
    (i : I) (a : A i) : x i a = x' i a :=
  PartB.finiteRobustMixedProfileUniqueStatement_proved hI hA g ((generic_iff g).mp hg) x x'
    ((finite_robust_iff g _).mp h) ((finite_robust_iff g _).mp h') i a

/-- The same result, for elaborations with countable type spaces. -/
theorem mixed_profile_b_countable (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (g : BaseGame I A) (hg : Generic g) (x x' : ∀ i, DiscreteProb (A i))
    (h : Robust (fun _ => True) g (fun a => ∏ i, x i (a i)))
    (h' : Robust (fun _ => True) g (fun a => ∏ i, x' i (a i))) (i : I) (a : A i) :
    x i a = x' i a :=
  PartB.robustMixedProfileUniqueStatement_proved hI hA g ((generic_iff g).mp hg) x x'
    ((robust_iff g _).mp h) ((robust_iff g _).mp h') i a

/-- The games that are not generic form a Lebesgue null set. -/
theorem not_generic_null (hA : ∀ i, 2 ≤ Fintype.card (A i)) :
    MeasureTheory.volume {g : BaseGame I A | ¬ Generic g} = 0 := by
  haveI (i : I) : Nonempty (A i) := Fintype.card_pos_iff.mp (by have := hA i; omega)
  have hset : {g : BaseGame I A | ¬ Generic g} = V3.exceptionalGames := by
    ext g
    simp only [Set.mem_setOf_eq, generic_iff, not_not]
  rw [hset]
  exact V3.nullStatement_proved

/-- info: 'KM.ExpandedB.main_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms main_b
/-- info: 'KM.ExpandedB.main_b_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms main_b_pairs
/--
info: 'KM.ExpandedB.corollary_b_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms corollary_b_finite
/--
info: 'KM.ExpandedB.corollary_b_countable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms corollary_b_countable
/--
info: 'KM.ExpandedB.mixed_profile_b_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms mixed_profile_b_finite
/--
info: 'KM.ExpandedB.mixed_profile_b_countable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms mixed_profile_b_countable
/--
info: 'KM.ExpandedB.not_generic_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms not_generic_null

end KM.ExpandedB
