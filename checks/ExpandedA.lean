import KM

/-!
# Theorem 1(a) and Corollary 1(a), written out

This file states the results of part (a) with definitions that follow the wording of the paper.
`EtaNormal`, `Close` and `StrictlyRobust` are written below.  `BNE`, `law`, `tvDist` and
`typeProb` are taken from `KM/PartB/ReaderForm.lean`, where they are written in the same way and
are proved to agree with the definitions of the project.  The lemmas `close_iff`,
`strictlyRobust_iff` and `finite_strictlyRobust_iff` prove the same for the definitions below.
In the four theorems at the end, only the proofs refer to the theorems of the project.

`KM.Elaboration` allows countable type spaces.  The condition `∀ i, Finite (E.Types i)` says that
the type space of `E` is finite.
-/

noncomputable section
open Classical

namespace KM.ExpandedA

open KM.PartB.Reader (typeProb BNE law tvDist bne_iff law_eq tvDist_eq)

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-! ## The definitions, as in the paper -/

/-- `def:normal`.  Type `ti` of player `i` is `η`-normal if, conditional on this type, the
expected value of `max_a |u_i(a,t) - g_i(a)|` is at most `η`. -/
def EtaNormal (g : BaseGame I A) (η : ℝ) (E : Elaboration I A) (i : I) (ti : E.Types i) : Prop :=
  (∑' t : (∀ j, E.Types j), if t i = ti then
      E.prior t * ⨆ a : ActionProfile I A, |E.payoff i a t - g i a| else 0) /
    typeProb E i ti ≤ η

/-- `def:normal`.  In an `(ε,η)`-elaboration, all players' types are `η`-normal with probability
at least `1 - ε`. -/
def Close (g : BaseGame I A) (ε η : ℝ) (E : Elaboration I A) : Prop :=
  0 ≤ ε ∧ 0 ≤ η ∧ 1 - ε ≤
    ∑' t : (∀ j, E.Types j), if ∀ i, EtaNormal g η E i (t i) then E.prior t else 0

/-- `def:robust`, first sentence, with the elaborations restricted to `scope`.  The action
distribution `μ` is strictly robust if, for every `δ > 0`, there exist `ε > 0` and `η > 0` such
that every `(ε,η)`-elaboration in `scope` has a BNE whose outcome is within `δ` of `μ`. -/
def StrictlyRobust (scope : Elaboration I A → Prop) (g : BaseGame I A)
    (μ : ActionProfile I A → ℝ) : Prop :=
  ((∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1) ∧
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧
      ∀ E : Elaboration I A, scope E → Close g ε η E →
        ∃ σ : (∀ j, E.Types j → DiscreteProb (A j)), BNE E σ ∧ tvDist (law E σ) μ ≤ δ

/-! ## Agreement with the definitions of the project -/

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem etaNormal_iff (g : BaseGame I A) (η : ℝ) (E : Elaboration I A) (i : I) (ti : E.Types i) :
    EtaNormal g η E i ti ↔ E.IsEtaNormal g η i ti := by
  simp only [EtaNormal, typeProb, Elaboration.IsEtaNormal, Elaboration.expectedDeviation,
    Elaboration.payoffDeviation, Elaboration.marginal, typeMarginal,
    DiscreteProb.eventMass, Set.mem_setOf_eq]

omit [∀ i, Fintype (A i)] in
theorem close_iff (g : BaseGame I A) (ε η : ℝ) (E : Elaboration I A) :
    Close g ε η E ↔ E.IsEpsilonEtaElaboration g ε η := by
  have hs : (∑' t : (∀ j, E.Types j), if ∀ i, EtaNormal g η E i (t i) then E.prior t else 0) =
      E.prior.eventMass {t | ∀ i, E.IsEtaNormal g η i (t i)} := by
    unfold DiscreteProb.eventMass
    refine tsum_congr fun t => ?_
    have h : (∀ i, EtaNormal g η E i (t i)) ↔
        t ∈ {t : E.State | ∀ i, E.IsEtaNormal g η i (t i)} :=
      forall_congr' fun i => etaNormal_iff g η E i (t i)
    by_cases ht : ∀ i, EtaNormal g η E i (t i)
    · rw [if_pos ht, if_pos (h.mp ht)]
    · rw [if_neg ht, if_neg fun hh => ht (h.mpr hh)]
  unfold Close Elaboration.IsEpsilonEtaElaboration
  rw [hs]

theorem strictlyRobust_iff (g : BaseGame I A) (μ : ActionProfile I A → ℝ) :
    StrictlyRobust (fun _ => True) g μ ↔ PartA.StrictlyRobustDistribution g μ := by
  constructor
  · rintro ⟨p, h⟩
    refine ⟨p, fun δ hδ => ?_⟩
    obtain ⟨ε, hε, η, hη, H⟩ := h δ hδ
    refine ⟨ε, hε, η, hη, fun ε' _ hle η' _ hle' E hE => ?_⟩
    obtain ⟨σ, hσ, hd⟩ := H E trivial ((close_iff g ε η E).mpr (hE.mono hle hle'))
    exact ⟨σ, (bne_iff E σ).mp hσ, hd⟩
  · rintro ⟨p, h⟩
    refine ⟨p, fun δ hδ => ?_⟩
    obtain ⟨ε, hε, η, hη, H⟩ := h δ hδ
    refine ⟨ε, hε, η, hη, fun E _ hE => ?_⟩
    obtain ⟨σ, hσ, hd⟩ := H ε hε le_rfl η hη le_rfl E ((close_iff g ε η E).mp hE)
    exact ⟨σ, (bne_iff E σ).mpr hσ, hd⟩

theorem finite_strictlyRobust_iff (g : BaseGame I A) (μ : ActionProfile I A → ℝ) :
    StrictlyRobust (fun E => ∀ i, Finite (E.Types i)) g μ ↔
      PartA.FiniteStrictlyRobustDistribution g μ := by
  constructor
  · rintro ⟨p, h⟩
    refine ⟨p, fun δ hδ => ?_⟩
    obtain ⟨ε, hε, η, hη, H⟩ := h δ hδ
    refine ⟨ε, hε, η, hη, fun ε' _ hle η' _ hle' E hF hE => ?_⟩
    obtain ⟨σ, hσ, hd⟩ := H E hF ((close_iff g ε η E).mpr (hE.mono hle hle'))
    exact ⟨σ, (bne_iff E σ).mp hσ, hd⟩
  · rintro ⟨p, h⟩
    refine ⟨p, fun δ hδ => ?_⟩
    obtain ⟨ε, hε, η, hη, H⟩ := h δ hδ
    refine ⟨ε, hε, η, hη, fun E hF hE => ?_⟩
    obtain ⟨σ, hσ, hd⟩ := H ε hε le_rfl η hη le_rfl E hF ((close_iff g ε η E).mp hE)
    exact ⟨σ, (bne_iff E σ).mpr hσ, hd⟩

/-! ## The results -/

/-- Theorem 1(a).  The elaboration has a finite type space, it has a BNE, and the supremum of the
distances between the outcomes of two of its BNEs is less than `ρ`. -/
theorem main_a (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (ε η ρ : ℝ) (hε : 0 < ε) (hη : 0 < η) (hρ : 0 < ρ) (g : BaseGame I A) :
    ∃ E : Elaboration I A, (∀ i, Finite (E.Types i)) ∧ Close g ε η E ∧ (∃ σ, BNE E σ) ∧
      sSup {r : ℝ | ∃ σ τ, BNE E σ ∧ BNE E τ ∧ r = tvDist (law E σ) (law E τ)} < ρ := by
  obtain ⟨E, hF, hC, ⟨σ, hσ⟩, hD⟩ :=
    PartA.mainTheoremAStatement_proved hI hA g ε hε η hη ρ hρ
  refine ⟨E, hF, (close_iff g ε η E).mpr hC, ⟨σ, (bne_iff E σ).mpr hσ⟩, ?_⟩
  have hset : {r : ℝ | ∃ σ τ, BNE E σ ∧ BNE E τ ∧ r = tvDist (law E σ) (law E τ)} =
      E.outcomeDistances := by
    ext r
    simp only [bne_iff, law_eq, tvDist_eq, Elaboration.outcomeDistances, Set.mem_setOf_eq]
  rw [hset]
  exact hD

/-- The same conclusion for each pair of BNEs. -/
theorem main_a_pairs (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (ε η ρ : ℝ) (hε : 0 < ε) (hη : 0 < η) (hρ : 0 < ρ) (g : BaseGame I A) :
    ∃ E : Elaboration I A, (∀ i, Finite (E.Types i)) ∧ Close g ε η E ∧ (∃ σ, BNE E σ) ∧
      ∃ r : ℝ, r < ρ ∧ ∀ σ τ, BNE E σ → BNE E τ → tvDist (law E σ) (law E τ) ≤ r := by
  obtain ⟨E, hF, hC, ⟨σ, hσ⟩, hD⟩ :=
    PartA.mainTheoremAStatement_proved hI hA g ε hε η hη ρ hρ
  exact ⟨E, hF, (close_iff g ε η E).mpr hC, ⟨σ, (bne_iff E σ).mpr hσ⟩, _, hD, fun σ τ h h' =>
    E.tv_le_outcomeDiameter ((bne_iff E σ).mp h) ((bne_iff E τ).mp h')⟩

/-- Corollary 1(a), for elaborations with finite type spaces.  At most one action distribution is
strictly robust. -/
theorem corollary_a_finite (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (g : BaseGame I A) (μ μ' : ActionProfile I A → ℝ)
    (h : StrictlyRobust (fun E => ∀ i, Finite (E.Types i)) g μ)
    (h' : StrictlyRobust (fun E => ∀ i, Finite (E.Types i)) g μ') : μ = μ' :=
  PartA.finiteStrictlyRobustUniqueStatement_proved hI hA g μ μ'
    ((finite_strictlyRobust_iff g μ).mp h) ((finite_strictlyRobust_iff g μ').mp h')

/-- Corollary 1(a), for elaborations with countable type spaces. -/
theorem corollary_a_countable (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (g : BaseGame I A) (μ μ' : ActionProfile I A → ℝ)
    (h : StrictlyRobust (fun _ => True) g μ) (h' : StrictlyRobust (fun _ => True) g μ') :
    μ = μ' :=
  PartA.strictlyRobustUniqueStatement_proved hI hA g μ μ'
    ((strictlyRobust_iff g μ).mp h) ((strictlyRobust_iff g μ').mp h')

/-- info: 'KM.ExpandedA.main_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms main_a
/-- info: 'KM.ExpandedA.main_a_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms main_a_pairs
/--
info: 'KM.ExpandedA.corollary_a_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms corollary_a_finite
/--
info: 'KM.ExpandedA.corollary_a_countable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms corollary_a_countable

end KM.ExpandedA
