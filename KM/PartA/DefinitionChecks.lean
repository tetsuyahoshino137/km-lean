import KM.PartA.MainTargets

/-!
# Checks of the definitions in `KM/PartA/MainTargets.lean`

These lemmas compare the new definitions with the existing ones and with the wording
of the paper.  They are not used in the proof of Theorem 1(a).
-/

noncomputable section

namespace KM

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

namespace Elaboration

variable (E : Elaboration I A)

theorem abs_le_payoffDeviation (g : BaseGame I A) (i : I) (t : E.State)
    (a : ActionProfile I A) : |E.payoff i a t - g i a| ≤ E.payoffDeviation g i t := by
  classical
  exact le_ciSup (f := fun a : ActionProfile I A => |E.payoff i a t - g i a|)
    (Set.finite_range _).bddAbove a

theorem payoffDeviation_nonneg (g : BaseGame I A) (i : I) (t : E.State) :
    0 ≤ E.payoffDeviation g i t := Real.iSup_nonneg fun _ => abs_nonneg _

theorem payoffDeviation_bounded (g : BaseGame I A) (i : I) :
    ∃ M : ℝ, ∀ t, E.payoffDeviation g i t ≤ M := by
  classical
  obtain ⟨M, hM, hu⟩ := E.payoff_bounded
  refine ⟨M + ∑ a, |g i a|, fun t => ?_⟩
  have hs : 0 ≤ ∑ a, |g i a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine Real.iSup_le (fun a => ?_) (by linarith)
  have h1 := abs_sub (E.payoff i a t) (g i a)
  have h2 : |g i a| ≤ ∑ a, |g i a| :=
    Finset.single_le_sum (fun b _ => abs_nonneg (g i b)) (Finset.mem_univ a)
  linarith [hu i a t]

/-- The series in `expectedDeviation` converges, so `tsum` has its usual meaning. -/
theorem expectedDeviation_summable (g : BaseGame I A) (i : I) (tᵢ : E.Types i)
    [DecidableEq (E.Types i)] :
    Summable fun t : E.State =>
      if t i = tᵢ then E.prior t * E.payoffDeviation g i t else 0 := by
  obtain ⟨M, hM⟩ := E.payoffDeviation_bounded g i
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_)
    (E.prior.summable_mass.mul_right |M|)
  · split_ifs
    · exact mul_nonneg (E.prior.nonneg t) (E.payoffDeviation_nonneg g i t)
    · exact le_rfl
  · split_ifs
    · exact mul_le_mul_of_nonneg_left ((hM t).trans (le_abs_self M)) (E.prior.nonneg t)
    · exact mul_nonneg (E.prior.nonneg t) (abs_nonneg M)

/-- `eq:exact_normality`: a type is `0`-normal if and only if it is normal in the
sense of the existing definition. -/
theorem isEtaNormal_zero_iff (g : BaseGame I A) (i : I) (tᵢ : E.Types i) :
    E.IsEtaNormal g 0 i tᵢ ↔ E.IsNormal g i tᵢ := by
  classical
  have hpos : 0 < E.marginal i tᵢ := E.positive_marginal i tᵢ
  have hterm : ∀ t : E.State,
      0 ≤ if t i = tᵢ then E.prior t * E.payoffDeviation g i t else 0 := by
    intro t
    split_ifs
    · exact mul_nonneg (E.prior.nonneg t) (E.payoffDeviation_nonneg g i t)
    · exact le_rfl
  constructor
  · intro h t ht hprior a
    have hsum : (∑' t : E.State,
        if t i = tᵢ then E.prior t * E.payoffDeviation g i t else 0) ≤ 0 := by
      have h' : (∑' t : E.State,
          if t i = tᵢ then E.prior t * E.payoffDeviation g i t else 0) /
            E.marginal i tᵢ ≤ 0 := by
        unfold IsEtaNormal expectedDeviation at h
        convert h
      simpa using (div_le_iff₀ hpos).mp h'
    have hle := ((E.expectedDeviation_summable g i tᵢ).le_tsum t
      (fun s _ => hterm s)).trans hsum
    rw [if_pos ht] at hle
    have hdev : E.payoffDeviation g i t ≤ 0 := by
      by_contra hcon
      exact absurd hle (not_le.mpr (mul_pos hprior (not_le.mp hcon)))
    have habs := (E.abs_le_payoffDeviation g i t a).trans hdev
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)
  · intro h
    have hzero : ∀ t : E.State,
        (if t i = tᵢ then E.prior t * E.payoffDeviation g i t else 0) = 0 := by
      intro t
      split_ifs with ht
      · rcases (E.prior.nonneg t).eq_or_lt with hp | hp
        · rw [← hp, zero_mul]
        · have hdev : E.payoffDeviation g i t = 0 := by
            unfold payoffDeviation
            simp [h t ht hp]
          rw [hdev, mul_zero]
      · rfl
    unfold IsEtaNormal expectedDeviation
    simp only [hzero, tsum_zero, zero_div, le_refl]

/-- An `(ε,0)`-elaboration is an `ε`-elaboration in the sense of the existing definition. -/
theorem isEpsilonEtaElaboration_zero_iff (g : BaseGame I A) (ε : ℝ) :
    E.IsEpsilonEtaElaboration g ε 0 ↔ E.IsEpsilonElaboration g ε := by
  unfold IsEpsilonEtaElaboration IsEpsilonElaboration
  simp only [isEtaNormal_zero_iff, le_refl, true_and]

/-- The sentence after `def:normal`: monotonicity in `ε` and `η`. -/
theorem IsEpsilonEtaElaboration.mono {E : Elaboration I A} {g : BaseGame I A}
    {ε ε' η η' : ℝ} (h : E.IsEpsilonEtaElaboration g ε η) (hε : ε ≤ ε') (hη : η ≤ η') :
    E.IsEpsilonEtaElaboration g ε' η' := by
  classical
  refine ⟨h.1.trans hε, h.2.1.trans hη, ?_⟩
  have hmass : E.prior.eventMass {t | ∀ i, E.IsEtaNormal g η i (t i)} ≤
      E.prior.eventMass {t | ∀ i, E.IsEtaNormal g η' i (t i)} := by
    refine Summable.tsum_le_tsum (fun t => ?_) (E.prior.eventMass_summable _)
      (E.prior.eventMass_summable _)
    by_cases ht : t ∈ {t : E.State | ∀ i, E.IsEtaNormal g η i (t i)}
    · have ht' : t ∈ {t : E.State | ∀ i, E.IsEtaNormal g η' i (t i)} :=
        fun i => le_trans (ht i) hη
      simp only [if_pos ht, if_pos ht', le_refl]
    · simp only [if_neg ht]
      split_ifs
      · exact E.prior.nonneg t
      · exact le_rfl
  linarith [h.2.2]

end Elaboration

end KM

namespace KM.PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

open Classical in
/-- The wording of `def:robust` in the paper: one `ε` and one `η` for each `δ`.
It is equivalent to `StrictlyRobustDistribution`, which has the shape of the existing
`KM.V3.RobustDistribution`. -/
theorem strictlyRobustDistribution_iff_paper (g : BaseGame I A)
    (μ : ActionProfile I A → ℝ) :
    StrictlyRobustDistribution g μ ↔
      IsProbability μ ∧ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧
        ∀ E : Elaboration I A, E.IsEpsilonEtaElaboration g ε η →
          ∃ σ : E.Strategy, E.IsBNE σ ∧ tv (E.outcomeMass σ) μ ≤ δ := by
  classical
  constructor
  · rintro ⟨hμ, h⟩
    refine ⟨hμ, fun δ hδ => ?_⟩
    obtain ⟨ε, hε, η, hη, H⟩ := h δ hδ
    exact ⟨ε, hε, η, hη, fun E hE => H ε hε le_rfl η hη le_rfl E hE⟩
  · rintro ⟨hμ, h⟩
    refine ⟨hμ, fun δ hδ => ?_⟩
    obtain ⟨ε, hε, η, hη, H⟩ := h δ hδ
    exact ⟨ε, hε, η, hη, fun _ _ hle _ _ hle' E hE => H E (hE.mono hle hle')⟩

end KM.PartA

#print axioms KM.Elaboration.isEtaNormal_zero_iff
#print axioms KM.Elaboration.isEpsilonEtaElaboration_zero_iff
#print axioms KM.Elaboration.IsEpsilonEtaElaboration.mono
#print axioms KM.PartA.strictlyRobustDistribution_iff_paper
