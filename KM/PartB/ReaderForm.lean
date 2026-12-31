import KM.PartA.DefinitionChecks
import KM.V3.CorollaryTargets

/-!
# Theorem 1(b) and Corollary 1(b): the definitions in the wording of the paper

Source: the paper, Sections `sec:model` and `sec:main_result`
(`def:elaboration`, `def:normal`, `eq:eta_normality`, the definitions of BNE, outcome and
TV distance, the set of generic games, `def:robust`).

The final statements of part (b) are the existing propositions of `KM/V3`, unchanged.
This file writes the notions that they use directly from the paper and proves that the two
versions agree.  The definitions take from the project only `KM.ActionProfile`, `KM.BaseGame`,
`KM.DiscreteProb` and the structure `KM.Elaboration` (type spaces, common prior, payoffs).
The file is a check of the statements and is not used in the proof of Theorem 1(b).
-/

noncomputable section
open Classical

namespace KM.PartB.Reader

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-! ## The notions, as the paper defines them -/

/-- A generic game: no player `i` has distinct actions `a`, `a'` with the same payoff against
all action profiles of the opponents.  Here `c` and `c'` are two action profiles that agree
except that player `i` plays `a` in `c` and `a'` in `c'`. -/
def Generic (g : BaseGame I A) : Prop :=
  ¬ ∃ i, ∃ a a' : A i, a ≠ a' ∧ ∀ c c' : ActionProfile I A,
    (∀ j, j ≠ i → c j = c' j) → c i = a → c' i = a' → g i c = g i c'

/-- `P({t_i} × T_{-i})`. -/
def typeProb (E : Elaboration I A) (i : I) (ti : E.Types i) : ℝ :=
  ∑' t : (∀ j, E.Types j), if t i = ti then E.prior t else 0

/-- `def:normal` with `η = 0`: the left-hand side of `eq:eta_normality` is at most `0`. -/
def Normal (g : BaseGame I A) (E : Elaboration I A) (i : I) (ti : E.Types i) : Prop :=
  (∑' t : (∀ j, E.Types j), if t i = ti then
      E.prior t * ⨆ a : ActionProfile I A, |E.payoff i a t - g i a| else 0) /
    typeProb E i ti ≤ 0

/-- An `ε`-elaboration: all players' types are normal with probability at least `1 - ε`. -/
def Close (g : BaseGame I A) (ε : ℝ) (E : Elaboration I A) : Prop :=
  0 ≤ ε ∧ 1 - ε ≤
    ∑' t : (∀ j, E.Types j), if ∀ i, Normal g E i (t i) then E.prior t else 0

/-- The maximand in the definition of BNE.  The sum over `a` runs over the action profiles
in which player `i` plays `b`.  Her own strategy does not enter. -/
def interim (E : Elaboration I A) (σ : ∀ j, E.Types j → DiscreteProb (A j))
    (i : I) (ti : E.Types i) (b : A i) : ℝ :=
  (∑' t : (∀ j, E.Types j), if t i = ti then
      E.prior t * ∑ a : ActionProfile I A, if a i = b then
        E.payoff i a t * ∏ j ∈ Finset.univ.erase i, σ j (t j) (a j) else 0 else 0) /
    typeProb E i ti

/-- BNE: the support of every type's mixed action consists of maximizers of `interim`. -/
def BNE (E : Elaboration I A) (σ : ∀ j, E.Types j → DiscreteProb (A j)) : Prop :=
  ∀ (i : I) (ti : E.Types i) (b : A i), σ i ti b ≠ 0 →
    ∀ c : A i, interim E σ i ti c ≤ interim E σ i ti b

/-- The outcome `μ_σ(a) = ∑_t P(t) ∏_i σ_i(a_i | t_i)`. -/
def law (E : Elaboration I A) (σ : ∀ j, E.Types j → DiscreteProb (A j))
    (a : ActionProfile I A) : ℝ :=
  ∑' t : (∀ j, E.Types j), E.prior t * ∏ i, σ i (t i) (a i)

/-- TV distance, one half of the sum of the absolute differences. -/
def tvDist (μ μ' : ActionProfile I A → ℝ) : ℝ := (∑ a, |μ a - μ' a|) / 2

/-- `def:robust`, second sentence, with the elaborations restricted to `scope`: for every
`δ > 0` there exists `ε > 0` such that every `ε`-elaboration in `scope` has a BNE whose outcome
is within `δ` of `μ`. -/
def Robust (scope : Elaboration I A → Prop) (g : BaseGame I A)
    (μ : ActionProfile I A → ℝ) : Prop :=
  ((∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1) ∧
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ E : Elaboration I A, scope E → Close g ε E →
        ∃ σ : (∀ j, E.Types j → DiscreteProb (A j)), BNE E σ ∧ tvDist (law E σ) μ ≤ δ

/-! ## Agreement with the existing definitions -/

omit [Fintype I] [∀ i, Fintype (A i)] in
/-- The complement of `exceptionalGames` is the set of generic games of the paper. -/
theorem generic_iff (g : BaseGame I A) : Generic g ↔ g ∉ V3.exceptionalGames := by
  unfold Generic V3.exceptionalGames
  rw [Set.mem_setOf_eq, not_iff_not]
  constructor
  · rintro ⟨i, a, a', hne, h⟩
    refine ⟨i, a, a', hne, fun p => ?_⟩
    refine h _ _ (fun j hj => ?_) ?_ ?_
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · exact Function.update_self _ _ _
    · exact Function.update_self _ _ _
  · rintro ⟨i, a, a', hne, h⟩
    refine ⟨i, a, a', hne, fun c c' hoff hc hc' => ?_⟩
    have h1 : Function.update c i a = c := by rw [← hc, Function.update_eq_self]
    have h2 : Function.update c i a' = c' := by
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, hc']
      · rw [Function.update_of_ne hj, hoff j hj]
    have := h c
    rwa [h1, h2] at this

/-- `ε`-elaborations: `0`-normality of `def:normal` against the existing `IsNormal`. -/
theorem close_iff (g : BaseGame I A) (ε : ℝ) (E : Elaboration I A) :
    Close g ε E ↔ E.IsEpsilonElaboration g ε := by
  have hn (i : I) (ti : E.Types i) : Normal g E i ti ↔ E.IsNormal g i ti := by
    rw [← E.isEtaNormal_zero_iff g i ti]
    simp only [Normal, typeProb, Elaboration.IsEtaNormal, Elaboration.expectedDeviation,
      Elaboration.payoffDeviation, Elaboration.marginal, typeMarginal,
      DiscreteProb.eventMass, Set.mem_setOf_eq]
  have hs : (∑' t : (∀ j, E.Types j), if ∀ i, Normal g E i (t i) then E.prior t else 0) =
      E.prior.eventMass {t | ∀ i, E.IsNormal g i (t i)} := by
    unfold DiscreteProb.eventMass
    refine tsum_congr fun t => ?_
    have h : (∀ i, Normal g E i (t i)) ↔ t ∈ {t : E.State | ∀ i, E.IsNormal g i (t i)} :=
      forall_congr' fun i => hn i (t i)
    by_cases ht : ∀ i, Normal g E i (t i)
    · rw [if_pos ht, if_pos (h.mp ht)]
    · rw [if_neg ht, if_neg fun hh => ht (h.mpr hh)]
  unfold Close Elaboration.IsEpsilonElaboration
  rw [hs]

/-- Interim expected payoffs: a sum over full action profiles in which player `i` plays `b`
against the existing sum over the opponents' action profiles. -/
theorem interim_eq (E : Elaboration I A) (σ : E.Strategy) (i : I) (ti : E.Types i) (b : A i) :
    interim E σ i ti b = E.interimPayoff σ i ti b := by
  have hs (t : E.State) :
      (∑ a : ActionProfile I A, if a i = b then
        E.payoff i a t * ∏ j ∈ Finset.univ.erase i, σ j (t j) (a j) else 0) =
      E.payoffAtState σ i b t := by
    let e := Equiv.piSplitAt i A
    let f : A i × (∀ j : {j : I // j ≠ i}, A j) → ℝ := fun z => if z.1 = b then
      E.payoff i (E.insertAction i z.1 z.2) t * ∏ j : {j : I // j ≠ i}, σ j (t j) (z.2 j) else 0
    have hf (a : ActionProfile I A) : (if a i = b then
        E.payoff i a t * ∏ j ∈ Finset.univ.erase i, σ j (t j) (a j) else 0) = f (e a) := by
      have hins : E.insertAction i (a i) (fun j : {j : I // j ≠ i} => a j) = a := by
        funext j
        unfold Elaboration.insertAction
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      have hprod : (∏ j ∈ Finset.univ.erase i, σ j (t j) (a j)) =
          ∏ j : {j : I // j ≠ i}, σ j (t j) (a j) :=
        Finset.prod_subtype _ (by simp) _
      change _ = if a i = b then E.payoff i
        (E.insertAction i (a i) (fun j : {j : I // j ≠ i} => a j)) t * _ else 0
      rw [hins, hprod]
      rfl
    rw [Finset.sum_congr rfl fun a _ => hf a, e.sum_comp f, Fintype.sum_prod_type]
    simp only [f, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
    unfold Elaboration.payoffAtState
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp only [interim, hs, typeProb, Elaboration.interimPayoff, Elaboration.interimNumerator,
    Elaboration.marginal, typeMarginal, DiscreteProb.eventMass, Set.mem_setOf_eq]

theorem bne_iff (E : Elaboration I A) (σ : E.Strategy) : BNE E σ ↔ E.IsBNE σ := by
  have hpos (i : I) (ti : E.Types i) (b : A i) : σ i ti b ≠ 0 ↔ 0 < σ i ti b :=
    ⟨fun h => lt_of_le_of_ne ((σ i ti).nonneg b) (Ne.symm h), ne_of_gt⟩
  simp only [BNE, hpos, interim_eq, Elaboration.IsBNE]

omit [∀ i, Fintype (A i)] in
theorem law_eq (E : Elaboration I A) (σ : E.Strategy) : law E σ = E.outcomeMass σ := rfl

theorem tvDist_eq (μ μ' : ActionProfile I A → ℝ) : tvDist μ μ' = tv μ μ' := rfl

omit [∀ i, Fintype (A i)] in
/-- The sentence after `def:normal`, for `η = 0`. -/
theorem close_mono {g : BaseGame I A} {ε ε' : ℝ} (h : ε ≤ ε') {E : Elaboration I A}
    (hE : Close g ε E) : Close g ε' E :=
  ⟨hE.1.trans h, (sub_le_sub_left h 1).trans hE.2⟩

/-- `def:robust`, for elaborations with countable type spaces: the wording of the paper against
the existing definition. -/
theorem robust_iff (g : BaseGame I A) (μ : ActionProfile I A → ℝ) :
    Robust (fun _ => True) g μ ↔ V3.RobustDistribution g μ := by
  constructor
  · rintro ⟨p, h⟩
    refine ⟨p, fun δ hδ => ?_⟩
    obtain ⟨ε, hε, H⟩ := h δ hδ
    refine ⟨ε, hε, fun ε' _ hle E hE => ?_⟩
    obtain ⟨σ, hσ, hd⟩ := H E trivial (close_mono hle ((close_iff g ε' E).mpr hE))
    exact ⟨σ, (bne_iff E σ).mp hσ, hd⟩
  · rintro ⟨p, h⟩
    refine ⟨p, fun δ hδ => ?_⟩
    obtain ⟨ε, hε, H⟩ := h δ hδ
    refine ⟨ε, hε, fun E _ hE => ?_⟩
    obtain ⟨σ, hσ, hd⟩ := H ε hε le_rfl E ((close_iff g ε E).mp hE)
    exact ⟨σ, (bne_iff E σ).mpr hσ, hd⟩

/-- `def:robust`, for elaborations with finite type spaces. -/
theorem finite_robust_iff (g : BaseGame I A) (μ : ActionProfile I A → ℝ) :
    Robust (fun E => ∀ i, Finite (E.Types i)) g μ ↔ V3.FiniteRobustDistribution g μ := by
  constructor
  · rintro ⟨p, h⟩
    refine ⟨p, fun δ hδ => ?_⟩
    obtain ⟨ε, hε, H⟩ := h δ hδ
    refine ⟨ε, hε, fun ε' _ hle E hF hE => ?_⟩
    obtain ⟨σ, hσ, hd⟩ := H E hF (close_mono hle ((close_iff g ε' E).mpr hE))
    exact ⟨σ, (bne_iff E σ).mp hσ, hd⟩
  · rintro ⟨p, h⟩
    refine ⟨p, fun δ hδ => ?_⟩
    obtain ⟨ε, hε, H⟩ := h δ hδ
    refine ⟨ε, hε, fun E hF hE => ?_⟩
    obtain ⟨σ, hσ, hd⟩ := H ε hε le_rfl E hF ((close_iff g ε E).mp hE)
    exact ⟨σ, (bne_iff E σ).mpr hσ, hd⟩

end KM.PartB.Reader

#print axioms KM.PartB.Reader.generic_iff
#print axioms KM.PartB.Reader.close_iff
#print axioms KM.PartB.Reader.bne_iff
#print axioms KM.PartB.Reader.robust_iff
#print axioms KM.PartB.Reader.finite_robust_iff
