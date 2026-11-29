import KM.V3.ProofTargets

noncomputable section
open scoped BigOperators
open Classical
namespace KM.V3.Prior.Data
open Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem mass_one_of_unique_max {B : Type} [Fintype B] (μ : DiscreteProb B)
    (s : B → ℝ) (a : B) (ha : ∀ c, c ≠ a → s c < s a)
    (hmax : ∀ c, 0 < μ c → ∀ d, s d ≤ s c) : μ a = 1 := by
  have hz (c : B) (h : c ≠ a) : μ c = 0 := by
    apply le_antisymm _ (μ.nonneg c)
    by_contra! hc
    exact (ha c h).not_ge (hmax c hc a)
  have ht := μ.finite_total
  rwa [Finset.sum_eq_single a (fun c _ => hz c) (by simp)] at ht

theorem commitment_interim (h : D.Valid) (σ : D.Strategy) (i : I) (a b : A i) :
    (D.elaboration h).interimPayoff σ i (D.commit i a) b = if b = a then 1 else 0 := by
  let E := D.elaboration h
  let ti := D.commit i a
  let v : ℝ := if b = a then 1 else 0
  have hs (t : D.Profile) (ht : t i = ti) : E.payoffAtState σ i b t = v := by
    unfold Elaboration.payoffAtState
    change (∑ c : Opp A i, (∏ j : {j : I // j ≠ i}, σ j (t j) (c j)) *
      D.payoff i (Geometry.insert i b c) t) = v
    have he (c : Opp A i) : D.payoff i (Geometry.insert i b c) t = v := by
      simp [payoff, ht, ti, commit, v, Geometry.insert]
    simp only [he, ← Finset.sum_mul, ← Fintype.prod_sum, DiscreteProb.finite_total,
      Finset.prod_const_one, one_mul]
  have hi (t : E.State) : E.interimNumerator σ i ti b t = (if t i = ti then E.prior t else 0) * v := by
    by_cases ht : t i = ti
    · simp only [Elaboration.interimNumerator, if_pos ht, hs t ht]
    · simp only [Elaboration.interimNumerator, if_neg ht, zero_mul]
  change (∑' t, E.interimNumerator σ i ti b t) / E.marginal i ti = v
  simp_rw [hi, tsum_mul_right]
  change E.marginal i ti * v / E.marginal i ti = v
  exact (div_eq_iff (show E.marginal i ti ≠ 0 from (E.positive_marginal i ti).ne')).mpr (mul_comm _ _)

theorem commitment_of_bne (h : D.Valid) (σ : D.Strategy) (hσ : (D.elaboration h).IsBNE σ)
    (i : I) (a : A i) : σ i (D.commit i a) a = 1 := by
  apply mass_one_of_unique_max _ ((D.elaboration h).interimPayoff σ i (D.commit i a)) a
  · intro c hc
    simp [D.commitment_interim h σ, hc]
  · exact hσ i (D.commit i a)

end KM.V3.Prior.Data
