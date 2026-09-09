import KM.CircuitForestApproximation
import KM.QuantileLabels

/-! All cumulative probabilities of one continuous joint target are
approximated by a finite family of expressions with one shared probe Q. -/
noncomputable section
namespace KM.OutputLabels
open scoped BigOperators
variable {P : Type} [Fintype P] (S : Set (P → ℝ)) [CompactSpace S] {K : ℕ}
  (r : C(S, Fin (K+1) → ℝ))

def cumulativeTarget (l : Fin K) : C(S, ℝ) :=
  ⟨fun x => cumulative (r x) (l.val+1), by
    unfold cumulative
    apply continuous_finset_sum
    intro a _
    by_cases ha : a.val < l.val+1
    · simp only [if_pos ha]
      exact (continuous_apply a).comp r.continuous
    · simp only [if_neg ha]
      exact continuous_const⟩

theorem cumulativeTarget_bounds (hr : ∀ x, IsProbability (r x)) (l : Fin K) (x : S) :
    0 ≤ cumulativeTarget S r l x ∧ cumulativeTarget S r l x ≤ 1 :=
  ⟨cumulative_nonneg _ (hr x) _, cumulative_le_one _ (hr x) _⟩

theorem exists_cumulative_circuits (hr : ∀ x, IsProbability (r x)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (e : Fin K → Circuit.Expr P) (Q : ℕ), 0 < Q ∧
      (∀ l y, 0 ≤ (e l).eval y ∧ (e l).eval y ≤ 1) ∧
      ∀ l (x : S) (y : P → ℝ), ‖y-x.val‖ ≤ 1/(Q : ℝ) →
        |(e l).eval y-cumulative (r x) (l.val+1)| < γ :=
  Circuit.exists_robust_forest S (cumulativeTarget S r) (cumulativeTarget_bounds S r hr) hγ

#print axioms exists_cumulative_circuits
end KM.OutputLabels
