import KM.V3.PriorTargets

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem totalMass_ne_zero_of_valid (h : D.Valid) : D.totalMass ≠ 0 := by
  intro he
  have hn := h.1.2
  simp only [priorMass, he, div_zero, Finset.sum_const_zero, zero_ne_one] at hn

theorem marginal_eq_of_valid (h : D.Valid) (i : I) (ti : D.Ty i) :
    (D.elaboration h).marginal i ti = D.unnormalizedMarginal i ti / D.totalMass := by
  letI : Fintype (D.elaboration h).State := inferInstanceAs (Fintype D.Profile)
  unfold Elaboration.marginal typeMarginal DiscreteProb.eventMass
  rw [tsum_fintype]
  unfold unnormalizedMarginal
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = ti
  · simp only [Set.mem_setOf_eq, ht, if_true]
    rfl
  · simp only [Set.mem_setOf_eq, ht, if_false, zero_div]

theorem numeratorBridgeStatement_proved : D.NumeratorBridgeStatement := by
  intro h σ i ti ai
  letI : Fintype (D.elaboration h).State := inferInstanceAs (Fintype D.Profile)
  unfold Elaboration.interimPayoff
  rw [tsum_fintype, D.marginal_eq_of_valid]
  have hper : ∀ t : D.Profile,
      (D.elaboration h).payoffAtState σ i ai t =
      ∑ a : Opp A i, D.payoff i (Geometry.insert i ai a) t *
        ∏ j : {j : I // j ≠ i}, σ j.val (t j.val) (a j) := by
    intro t
    unfold Elaboration.payoffAtState
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hsum : (∑ t : (D.elaboration h).State, (D.elaboration h).interimNumerator σ i ti ai t) =
      D.numerator D.pi σ i ti ai / D.totalMass := by
    unfold numerator
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    unfold Elaboration.interimNumerator
    rw [hper]
    by_cases ht : t i = ti
    · simp only [ht, if_true]
      change D.pi t / D.totalMass * _ = _ / D.totalMass
      ring
    · simp [ht]
  rw [hsum]
  field_simp [D.totalMass_ne_zero_of_valid h]

end KM.V3.Prior.Data
