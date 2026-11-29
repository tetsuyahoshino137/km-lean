import KM.V3.ComparisonSupports

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry

private theorem expectation_one_coordinate {K : Type} {B : K → Type} [Fintype K] [DecidableEq K] [∀ k, Fintype (B k)]
    (μ : ∀ k, DiscreteProb (B k)) (j : K) (v : B j → ℝ) :
    (∑ c : ∀ k, B k, v (c j) * ∏ k, μ k (c k)) = ∑ a, v a * μ j a := by
  let m : ∀ k, B k → ℝ := Function.update (fun _ _ => 1) j v
  have honly (c : ∀ k, B k) : ∏ k, m k (c k) = v (c j) := by
    rw [Finset.prod_eq_single j]
    · simp [m]
    · intro k _ hk; simp [m,Function.update_of_ne hk]
    · simp
  calc
    _ = ∑ c : ∀ k, B k, ∏ k, (m k (c k) * μ k (c k)) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.prod_mul_distrib, honly]
    _ = ∏ k, ∑ a, m k a * μ k a := by rw [Fintype.prod_sum]
    _ = _ := by
      rw [Finset.prod_eq_single j]
      · simp [m]
      · intro k _ hk; simp [m,Function.update_of_ne hk,DiscreteProb.finite_total]
      · simp

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

def pureAt (σ : D.Strategy) (i : I) (a : A i) (t : D.Profile) : ℝ :=
  ∑ c : Opp A i, D.payoff i (Geometry.insert i a c) t * ∏ j : {j : I // j ≠ i}, σ j.val (t j.val) (c j)

theorem numerator_eq (mass : D.Profile → ℝ) (σ : D.Strategy) (i : I) (u : D.Ty i) (a : A i) :
    D.numerator mass σ i u a = ∑ t : D.Profile, if t i = u then mass t * D.pureAt σ i a t else 0 := rfl

theorem pureAt_local (σ : D.Strategy) (i j : I) (hj : j ≠ i) (a : A i) (t : D.Profile) (v : A j → ℝ)
    (h : ∀ c : Opp A i, D.payoff i (Geometry.insert i a c) t = v (c ⟨j,hj⟩)) :
    D.pureAt σ i a t = ∑ a', v a' * σ j (t j) a' := by
  simp only [pureAt,h]
  exact expectation_one_coordinate (fun k : {j : I // j ≠ i} => σ k.val (t k.val)) ⟨j,hj⟩ v

theorem pureAt_const (σ : D.Strategy) (i : I) (a : A i) (t : D.Profile) (v : ℝ)
    (h : ∀ c : Opp A i, D.payoff i (Geometry.insert i a c) t = v) :
    D.pureAt σ i a t = v := by
  simp only [pureAt,h,← Finset.mul_sum,← Fintype.prod_sum,DiscreteProb.finite_total,
    Finset.prod_const_one,mul_one]

theorem designated_distinct (i : I) : D.designatedZero i ≠ D.designatedOne i := by
  simp [designatedZero,designatedOne,Fin.ext_iff]

/-- Unnormalized payoff at a single original opponent type in a comparison profile. -/
theorem pureAt_compare_original (σ : D.Strategy) (i j : I) (hj : j ≠ i) (x : D.Large)
    (r : Fin D.J) (l : Cut A j) (o : D.Original) (a : A i) :
    let t := D.comparisonProfile i j hj x r l (D.orig j o)
    D.pureAt σ i a t = if a = D.designatedOne i then
      ((1 - D.b) * cum j (σ j (D.orig j o)) l + D.chi x.val j r l) /
        (2 - D.b + |D.chi x.val j r l|)
      else if a = D.designatedZero i then 0 else -1 := by
  let t := D.comparisonProfile i j hj x r l (D.orig j o)
  have hi : t i = D.compare i x j hj r l := by simp [t,comparisonProfile]
  have htj : t j = D.orig j o := by simp [t,comparisonProfile,Function.update_of_ne hj]
  let χ := D.chi x.val j r l
  let val (a' : A j) : ℝ := if a = D.designatedOne i then
    ((1-D.b) * (if first j l a' then 1 else 0) + χ) / (2-D.b+|χ|)
    else if a = D.designatedZero i then 0 else -1
  have hp : ∀ c : Opp A i, D.payoff i (Geometry.insert i a c) t = val (c ⟨j,hj⟩) := by
    intro c
    simp [payoff,hi,compare,comparisonPayoff,htj,Geometry.insert,hj,val,χ]
  change D.pureAt σ i a t = _
  rw [D.pureAt_local σ i j hj a t val hp,htj]
  by_cases h1 : a = D.designatedOne i
  · simp only [val,if_pos h1]
    let μ := σ j (D.orig j o)
    change (∑ u, (((1-D.b) * (if first j l u then 1 else 0) + χ) / _) * μ u) = _
    simp only [div_mul_eq_mul_div,← Finset.sum_div,add_mul,mul_assoc,Finset.sum_add_distrib,
      ← Finset.mul_sum, μ.finite_total, mul_one, ite_mul, zero_mul, one_mul, cum, μ, χ]
  · by_cases h0 : a = D.designatedZero i
    · simp [val,h0,D.designated_distinct]
    · simp [val,h1,h0,DiscreteProb.finite_total]

end KM.V3.Prior.Data
