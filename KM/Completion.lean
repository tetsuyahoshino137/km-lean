import KM.Compactness

/-!
# The quantitative completion, conditional on the construction's inputs

Source: `260908main5.tex`, lines 803–852 and 947–960.
The nonempty equilibrium sets, realization limit property, continuous outcome
map and prior parameter bounds are explicit inputs. This file proves their
fixed-level consequences; it does not assert that the manuscript's preceding
analytic or realization propositions have been proved in Lean.
-/

namespace KM

open Filter Topology

variable {A : Type*} [Fintype A]

theorem fixed_level_uniform_tv {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [CompactSpace X]
    (B : ℕ → Set X) (F : Set X) (hne : ∀ n, (B n).Nonempty)
    (hlimit : SelectionLimitProperty B F)
    (outcome : X → A → ℝ) (houtcome : Continuous outcome) (center : A → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hF : ∀ x ∈ F, tv (outcome x) center < ρ / 8) :
    ∀ᶠ n in atTop, ∀ x ∈ B n, tv (outcome x) center < ρ / 4 := by
  apply eventually_all_lt_of_selection_limits B F hne hlimit
    (fun x => tv (outcome x) center) (continuous_tv_right outcome houtcome center)
  intro x hx
  have := hF x hx
  linarith

/-- The same implementation index satisfies the all-equilibria conclusion
and the small residual bound. No interchange of N and l occurs here. -/
theorem exists_implementation_index {Q : ℕ → Prop} {τ : ℕ → ℝ} {ε ρ : ℝ}
    (hQ : ∀ᶠ n in atTop, Q n) (hτ : Tendsto τ atTop (𝓝 0))
    (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ n, Q n ∧ τ n < min (ε / 4) (ρ / 16) := by
  have hsmall : 0 < min (ε / 4) (ρ / 16) := lt_min (by linarith) (by linarith)
  have hevent : ∀ᶠ n in atTop, τ n < min (ε / 4) (ρ / 16) :=
    hτ.eventually (Iio_mem_nhds hsmall)
  exact (hQ.and hevent).exists

/-- The arithmetic of the abnormality and added-state budgets. -/
theorem implementation_budgets {ε ρ K εstar Dκ τ abnormal Λ : ℝ}
    (hε : 0 < ε) (_hρ : 0 < ρ) (hstar : 0 ≤ εstar)
    (hKε : K * εstar < ε / 4) (hDε : Dκ < ε / 4) (hτε : τ < ε / 4)
    (hKρ : K * εstar < ρ / 16) (hDρ : Dκ < ρ / 16) (hτρ : τ < ρ / 16)
    (habnormal : abnormal ≤ K * εstar + Dκ + τ)
    (hΛ : Λ ≤ Dκ + (K - 1) * εstar + τ) :
    abnormal < 3 * ε / 4 ∧ abnormal < ε ∧ Λ < 3 * ρ / 16 := by
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

theorem full_outcome_radius {p χ center : A → ℝ} {Λ ρ : ℝ}
    (hp : IsProbability p) (hχ : ∀ a, 0 ≤ χ a)
    (hmass : (∑ a, χ a) = Λ) (hΛ : 0 ≤ Λ)
    (hadded : Λ < 3 * ρ / 16) (hrestricted : tv p center < ρ / 4) :
    tv (addedOutcome p χ Λ) center < 7 * ρ / 16 := by
  have hadd := addedOutcome_tv_le_mass hp hχ hmass hΛ
  have htri := tv_triangle (addedOutcome p χ Λ) p center
  linarith

/-- The diameter is the supremum of *every pair* of full outcomes. -/
noncomputable def outcomeDiameter {E : Type*} (outcome : E → A → ℝ) : ℝ :=
  sSup (Set.range fun pair : E × E => tv (outcome pair.1) (outcome pair.2))

/-- Passing from strict pointwise radius bounds to a non-strict supremum bound
is essential: the proof does not confuse `∀ pair, d < c` with `sup d < c`. -/
theorem outcomeDiameter_le_of_radius {E : Type*} [Nonempty E]
    (outcome : E → A → ℝ) (center : A → ℝ) {ρ : ℝ}
    (hradius : ∀ e, tv (outcome e) center < 7 * ρ / 16) :
    outcomeDiameter outcome ≤ 7 * ρ / 8 := by
  apply csSup_le (Set.range_nonempty _)
  rintro d ⟨⟨e, e'⟩, rfl⟩
  have htri := tv_triangle (outcome e) center (outcome e')
  have hleft := hradius e
  have hright := hradius e'
  rw [tv_symm center (outcome e')] at htri
  linarith

/-- Fully proved conditional completion: given each equilibrium's original
law and added action measure satisfying the displayed inputs, the supremum
of all complete equilibrium-outcome distances is at most 7ρ/8 and below ρ. -/
theorem completion_sup_bound_conditional {E : Type*} [Nonempty E]
    (original added : E → A → ℝ) (center : A → ℝ) {Λ ρ : ℝ}
    (hρ : 0 < ρ) (hΛ : 0 ≤ Λ) (hadded : Λ < 3 * ρ / 16)
    (hprob : ∀ e, IsProbability (original e))
    (hnonneg : ∀ e a, 0 ≤ added e a)
    (hmass : ∀ e, (∑ a, added e a) = Λ)
    (hrestricted : ∀ e, tv (original e) center < ρ / 4) :
    outcomeDiameter (fun e => addedOutcome (original e) (added e) Λ) ≤ 7 * ρ / 8 ∧
      outcomeDiameter (fun e => addedOutcome (original e) (added e) Λ) < ρ := by
  have hbound : outcomeDiameter (fun e => addedOutcome (original e) (added e) Λ) ≤
      7 * ρ / 8 := by
    apply outcomeDiameter_le_of_radius _ center
    intro e
    exact full_outcome_radius (hprob e) (hnonneg e) (hmass e) hΛ hadded (hrestricted e)
  exact ⟨hbound, by linarith⟩

end KM
