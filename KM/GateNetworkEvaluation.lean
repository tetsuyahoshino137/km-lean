import KM.GateNetwork

/-! The feedforward specification has an actual recursively computed value.
Its characterization assumes only the displayed finite algebraic equations;
`GateNetworkEquilibrium` derives those equations from the actual BNE. -/
noncomputable section
namespace KM.GateNetwork
open scoped BigOperators
variable {T B : Type} {M : ℕ} [Fintype T] [Fintype B]

def Specification.eval (N : Specification T B M) (x : T → B → ℝ) (n : Fin M) : ℝ :=
  clip01 ((∑ t, ∑ b, N.input n t b * x t b) + N.bias n +
    ∑ j : Fin M, if _h : j < n then N.coefficient n j * N.eval x j else 0)
termination_by n.val

theorem Specification.eval_equation (N : Specification T B M) (x : T → B → ℝ) (n : Fin M) :
    N.eval x n = clip01 (N.affineInput x (N.eval x) n) := by
  rw [Specification.eval]
  congr 1
  unfold Specification.affineInput
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j < n <;> simp [Specification.wire, h]

theorem Specification.eval_bounds (N : Specification T B M) (x : T → B → ℝ) (n : Fin M) :
    0 ≤ N.eval x n ∧ N.eval x n ≤ 1 := by
  rw [Specification.eval_equation]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem Specification.eq_eval_of_gate_equations (N : Specification T B M) (x : T → B → ℝ)
    (z : Fin M → ℝ) (hz : ∀ n, z n = clip01 (N.affineInput x z n)) :
    z = N.eval x := by
  funext n
  have hall : ∀ k : ℕ, ∀ n : Fin M, n.val = k → z n = N.eval x n := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hn
      rw [hz n, Specification.eval_equation]
      congr 1
      unfold Specification.affineInput
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j < n
      · rw [ih j.val (by simpa only [← hn] using h) j rfl]
      · simp [Specification.wire, h]
  exact hall n.val n rfl

#print axioms Specification.eq_eval_of_gate_equations
end KM.GateNetwork
