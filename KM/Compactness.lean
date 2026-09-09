import KM.TotalVariation

/-!
# Fixed-level compactness and uniformity over all equilibria

Source: `260908main5.tex`, lines 793–811.
The topological implication is proved here. Its `SelectionLimitProperty` input
is explicitly the still-separate realization proposition (c), not a proof of
that proposition or of the construction of the finite elaborations.
-/

namespace KM

open Filter Topology

/-- A mixed action simplex, using exactly `IsProbability` from the TV file. -/
abbrev ProbabilitySimplex (A : Type*) [Fintype A] := {p : A → ℝ // IsProbability p}

instance probabilitySimplex_compact (A : Type*) [Fintype A] :
    CompactSpace (ProbabilitySimplex A) := by
  change CompactSpace ↥(stdSimplex ℝ A)
  infer_instance

/-- The strategy space has one probability simplex per player-type coordinate. -/
abbrev FiniteStrategySpace (C A : Type*) [Fintype A] := C → ProbabilitySimplex A

theorem finite_strategy_space_compact (C A : Type*) [Fintype C] [Fintype A] :
    CompactSpace (FiniteStrategySpace C A) := inferInstance

theorem finite_strategy_space_firstCountable (C A : Type*) [Fintype C] [Fintype A] :
    FirstCountableTopology (FiniteStrategySpace C A) := inferInstance

/-- Different player-types may have different finite action sets. -/
abbrev DependentStrategySpace (C : Type*) (A : C → Type*) [∀ c, Fintype (A c)] :=
  ∀ c, ProbabilitySimplex (A c)

theorem dependent_strategy_space_compact (C : Type*) (A : C → Type*)
    [Fintype C] [∀ c, Fintype (A c)] : CompactSpace (DependentStrategySpace C A) :=
  inferInstance

theorem dependent_strategy_space_firstCountable (C : Type*) (A : C → Type*)
    [Fintype C] [∀ c, Fintype (A c)] : FirstCountableTopology (DependentStrategySpace C A) :=
  inferInstance

variable {X : Type*}

/-- Fill every index not in an injective subsequence with a valid arbitrary
selection. In particular this applies to the manuscript's missing BNE indices. -/
theorem extend_subsequence_selection (B : ℕ → Set X)
    (hne : ∀ n, (B n).Nonempty) {φ : ℕ → ℕ} (hφ : Function.Injective φ)
    (u : ℕ → X) (hu : ∀ k, u k ∈ B (φ k)) :
    ∃ v : ℕ → X, (∀ n, v n ∈ B n) ∧ v ∘ φ = u := by
  classical
  let v : ℕ → X := fun n =>
    if h : ∃ k, φ k = n then u (Classical.choose h) else Classical.choose (hne n)
  refine ⟨v, ?_, ?_⟩
  · intro n
    dsimp [v]
    split_ifs with h
    · have heq := Classical.choose_spec h
      simpa only [heq] using hu (Classical.choose h)
    · exact Classical.choose_spec (hne n)
  · funext k
    change v (φ k) = u k
    dsimp [v]
    split_ifs with h
    · have heq : Classical.choose h = k := hφ (Classical.choose_spec h)
      rw [heq]
    · exact (h ⟨k, rfl⟩).elim

variable [TopologicalSpace X]

/-- The exact maximum-payoff residual equalities displayed at manuscript
lines 795–797 form a closed set whenever evaluations and probabilities are
continuous. This assertion does not assume a closed equilibrium set. -/
theorem feedback_residual_set_closed {C A : Type*} [Fintype A] [Nonempty A]
    (p w : C → A → X → ℝ)
    (hp : ∀ c a, Continuous (p c a)) (hw : ∀ c a, Continuous (w c a)) :
    IsClosed {x | ∀ c a, p c a x *
      (Finset.univ.sup' Finset.univ_nonempty (fun b => w c b x) - w c a x) = 0} := by
  have hmax (c : C) : Continuous
      (fun x => Finset.univ.sup' Finset.univ_nonempty (fun b => w c b x)) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty (fun b _ => hw c b)
  have hclosed : IsClosed (⋂ c, ⋂ a, {x | p c a x *
      (Finset.univ.sup' Finset.univ_nonempty (fun b => w c b x) - w c a x) = 0}) :=
    isClosed_iInter fun c => isClosed_iInter fun a =>
      isClosed_eq ((hp c a).mul ((hmax c).sub (hw c a))) continuous_const
  simpa only [Set.iInter_setOf] using hclosed

/-- Proposition (c) in the exact form used by the compactness argument:
every convergent subsequence of every full-index selection has its limit in F. -/
def SelectionLimitProperty (B : ℕ → Set X) (F : Set X) : Prop :=
  ∀ (v : ℕ → X), (∀ n, v n ∈ B n) →
    ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ x, Tendsto (v ∘ φ) atTop (𝓝 x) → x ∈ F

variable [FirstCountableTopology X] [CompactSpace X]

/-- Nonemptiness of the feedback set from compactness, nonempty BNE sets,
and the realization limit property. No feedback-equilibrium existence axiom. -/
theorem limit_set_nonempty (B : ℕ → Set X) (F : Set X)
    (hne : ∀ n, (B n).Nonempty) (hlimit : SelectionLimitProperty B F) :
    F.Nonempty := by
  classical
  choose v hv using hne
  obtain ⟨x, φ, hφ, htendsto⟩ := CompactSpace.tendsto_subseq v
  exact ⟨x, hlimit v hv φ hφ x htendsto⟩

/-- At one fixed compact strategy space, the conclusion is uniform over every
equilibrium in every sufficiently late realization. The proof actually fills
the indices omitted when selecting the bad subsequence. -/
theorem eventually_all_mem_of_selection_limits (B : ℕ → Set X) (F U : Set X)
    (hne : ∀ n, (B n).Nonempty) (hlimit : SelectionLimitProperty B F)
    (hU : IsOpen U) (hFU : F ⊆ U) :
    ∀ᶠ n in atTop, B n ⊆ U := by
  classical
  by_contra hnot
  have hbad : ∃ᶠ n in atTop, ∃ x, x ∈ B n ∧ x ∉ U := by
    simpa only [Set.subset_def, not_forall, Classical.not_imp, exists_prop] using
      (Filter.not_eventually.mp hnot)
  obtain ⟨φ, hφ, hbadφ⟩ := Filter.extraction_of_frequently_atTop hbad
  choose u hu houtside using hbadφ
  obtain ⟨v, hv, hfill⟩ := extend_subsequence_selection B hne hφ.injective u hu
  obtain ⟨x, ψ, hψ, htendsto⟩ := CompactSpace.tendsto_subseq u
  have htendsto' : Tendsto (v ∘ (φ ∘ ψ)) atTop (𝓝 x) := by
    simpa only [← Function.comp_assoc, hfill] using htendsto
  have hxF : x ∈ F := hlimit v hv (φ ∘ ψ) (hφ.comp hψ) x htendsto'
  have hxoutside : x ∈ Uᶜ := hU.isClosed_compl.mem_of_tendsto htendsto
    (Filter.Eventually.of_forall fun k => houtside (ψ k))
  exact hxoutside (hFU hxF)

/-- The continuous-outcome version used at lines 803–809. -/
theorem eventually_all_lt_of_selection_limits (B : ℕ → Set X) (F : Set X)
    (hne : ∀ n, (B n).Nonempty) (hlimit : SelectionLimitProperty B F)
    (f : X → ℝ) (hf : Continuous f) {r : ℝ} (hF : ∀ x ∈ F, f x < r) :
    ∀ᶠ n in atTop, ∀ x ∈ B n, f x < r := by
  exact eventually_all_mem_of_selection_limits B F {x | f x < r} hne hlimit
    (isOpen_lt hf continuous_const) hF

end KM
