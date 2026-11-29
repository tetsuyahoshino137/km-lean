import KM.Model

noncomputable section

open scoped BigOperators

namespace KM.V3

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- The probability of any one action under a product distribution is its
probability in that player's mixed action. -/
theorem independentAction_marginal (x : ∀ i, DiscreteProb (A i)) (i : I) (a : A i) :
    typeMarginal I (independentAction I A x) i a = x i a := by
  classical
  let e := Equiv.piSplitAt i A
  let m : A i × (∀ j : {j : I // j ≠ i}, A j) → ℝ :=
    fun z => if z.1 = a then x i z.1 * ∏ j, x j.val (z.2 j) else 0
  have opponents_total : (∑ u : ∀ j : {j : I // j ≠ i}, A j, ∏ j, x j.val (u j)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [DiscreteProb.finite_total]
  unfold typeMarginal DiscreteProb.eventMass
  rw [tsum_fintype]
  calc
    _ = ∑ p : ActionProfile I A, m (e p) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p i = a
      · simp only [Set.mem_setOf_eq, hp, if_true]
        change (∏ j, x j (p j)) =
          if p i = a then x i (p i) * ∏ j : {j : I // j ≠ i}, x j.val (p j.val) else 0
        rw [if_pos hp, Fintype.prod_eq_mul_prod_subtype_ne (fun j => x j (p j)) i]
      · simp [m, e, hp]
    _ = ∑ z, m z := e.sum_comp m
    _ = x i a := by
      rw [Fintype.sum_prod_type]
      have fiber (z : A i) : (∑ u, m (z, u)) = if z = a then x i z else 0 := by
        by_cases h : z = a
        · simp only [m, if_pos h, ← Finset.mul_sum, opponents_total, mul_one]
        · simp [m, h]
      simp_rw [fiber]
      simp

end KM.V3
