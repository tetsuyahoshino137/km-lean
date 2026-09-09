import KM.HelperIncentives

/-! Exact expectations of affine read states for any finite number of players.
All other opponents may mix arbitrarily. The finite observation-state layout
realizing these displayed payoff tables is a separate construction. -/
noncomputable section
namespace KM
open scoped BigOperators
local instance readStatesPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- A function of one coordinate under the independent action distribution
has its coordinate marginal as its expectation; all other mixtures integrate to one. -/
theorem independentAction_expectation_coordinate
    {J : Type} {B : J → Type} [DecidableEq J] [Fintype J] [∀ j, Fintype (B j)]
    (p : ∀ j, DiscreteProb (B j)) (j : J) (f : B j → ℝ) :
    (∑ a : ∀ k, B k, (∏ k, p k (a k)) * f (a j)) = ∑ b, p j b * f b := by
  classical
  let q : ∀ k, B k → ℝ := fun k b => p k b * if h : k = j then f (h ▸ b) else 1
  have hprod (a : ∀ k, B k) : (∏ k, q k (a k)) = (∏ k, p k (a k)) * f (a j) := by
    dsimp only [q]
    rw [Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_dite_eq' j (fun k h => f (h ▸ a k))
  calc
    (∑ a : ∀ k, B k, (∏ k, p k (a k)) * f (a j)) = ∑ a : ∀ k, B k, ∏ k, q k (a k) := by
      exact Finset.sum_congr rfl (fun a _ => (hprod a).symm)
    _ = ∏ k, ∑ b, q k b := (Fintype.prod_sum q).symm
    _ = ∑ b, p j b * f b := by
      rw [Finset.prod_eq_single j]
      · simp [q]
      · intro k _ hkj
        simp [q, hkj, DiscreteProb.finite_total]
      · simp

theorem independentAction_expectation_affine_indicator
    {J : Type} {B : J → Type} [DecidableEq J] [Fintype J] [∀ j, Fintype (B j)]
    (p : ∀ j, DiscreteProb (B j)) (j : J) (b : B j) (c d : ℝ) :
    (∑ a : ∀ k, B k, (∏ k, p k (a k)) * (c * (if a j = b then 1 else 0) + d)) =
      c * p j b + d := by
  classical
  rw [independentAction_expectation_coordinate p j (fun a => c * (if a = b then 1 else 0) + d)]
  simp_rw [mul_add, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, (p j).finite_total, one_mul]
  simp [mul_comm]

namespace Elaboration
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
local instance readStatesIndexDecidableEq : DecidableEq I := Classical.decEq I
variable (E : Elaboration I A)

/-- Exact read-state calculation in the original elaboration. The receiver is
excluded from the opponent product, while the source and every filler retain
arbitrary behavioral mixtures. -/
theorem payoffAtState_affine_read (σ : E.Strategy) (i j : I) (hji : j ≠ i)
    (high low : A i) (b : A j) (t : E.State) (c d : ℝ)
    (hread : ∀ a : E.OpponentAction i,
      E.payoff i (E.insertAction i high a) t - E.payoff i (E.insertAction i low a) t =
        c * (if a ⟨j, hji⟩ = b then 1 else 0) + d) :
    E.payoffAtState σ i high t - E.payoffAtState σ i low t = c * σ j (t j) b + d := by
  classical
  unfold payoffAtState
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, hread]
  exact independentAction_expectation_affine_indicator
    (fun k : {k : I // k ≠ i} => σ k (t k)) ⟨j, hji⟩ b c d

/-- Statewise equal high/low payoff tables have zero incentive contribution. -/
theorem payoffAtState_sub_eq_zero (σ : E.Strategy) (i : I)
    (high low : A i) (t : E.State)
    (hpassive : ∀ a : E.OpponentAction i,
      E.payoff i (E.insertAction i high a) t - E.payoff i (E.insertAction i low a) t = 0) :
    E.payoffAtState σ i high t - E.payoffAtState σ i low t = 0 := by
  classical
  unfold payoffAtState
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, hpassive, mul_zero]
  exact Finset.sum_const_zero

/-- Absolute summability from the elaboration's own payoff bound justifies
moving the difference inside the full countable state sum. -/
theorem expectedPayoffNumerator_sub_eq (σ : E.Strategy) (i : I)
    (ti : E.Types i) (high low : A i) :
    E.expectedPayoffNumerator σ i ti high - E.expectedPayoffNumerator σ i ti low =
      ∑' t : E.State, if t i = ti then E.prior t *
        (E.payoffAtState σ i high t - E.payoffAtState σ i low t) else 0 := by
  unfold expectedPayoffNumerator
  rw [← (E.interimNumerator_summable σ i ti high).tsum_sub
    (E.interimNumerator_summable σ i ti low)]
  apply tsum_congr
  intro t
  simp only [interimNumerator]
  split_ifs <;> ring

/-- A whole collection of affine read-state formulas lifts to the exact total
payoff numerator. The coefficients may vary from state to state. -/
theorem expectedPayoffNumerator_affine_reads (σ : E.Strategy) (i j : I) (hji : j ≠ i)
    (ti : E.Types i) (high low : A i) (b : A j) (c d : E.State → ℝ)
    (hread : ∀ t : E.State, t i = ti → ∀ a : E.OpponentAction i,
      E.payoff i (E.insertAction i high a) t - E.payoff i (E.insertAction i low a) t =
        c t * (if a ⟨j, hji⟩ = b then 1 else 0) + d t) :
    E.expectedPayoffNumerator σ i ti high - E.expectedPayoffNumerator σ i ti low =
      ∑' t : E.State, if t i = ti then E.prior t * (c t * σ j (t j) b + d t) else 0 := by
  rw [E.expectedPayoffNumerator_sub_eq]
  apply tsum_congr
  intro t
  split_ifs with ht
  · rw [E.payoffAtState_affine_read σ i j hji high low b t (c t) (d t) (hread t ht)]
  · rfl

/-- Only finitely many active states contribute. Passive states containing
this type may have arbitrary mass and equal high/low payoff tables. -/
theorem expectedPayoffNumerator_active_sum (σ : E.Strategy) (i : I)
    (ti : E.Types i) (high low : A i) (active : Finset E.State)
    (hpassive : ∀ t : E.State, t i = ti → t ∉ active → ∀ a : E.OpponentAction i,
      E.payoff i (E.insertAction i high a) t - E.payoff i (E.insertAction i low a) t = 0) :
    E.expectedPayoffNumerator σ i ti high - E.expectedPayoffNumerator σ i ti low =
      ∑ t ∈ active, if t i = ti then E.prior t *
        (E.payoffAtState σ i high t - E.payoffAtState σ i low t) else 0 := by
  rw [E.expectedPayoffNumerator_sub_eq]
  apply tsum_eq_sum
  intro t ht
  split_ifs with htype
  · rw [E.payoffAtState_sub_eq_zero σ i high low t (hpassive t htype ht), mul_zero]
  · rfl

/-- A single active read state and arbitrary many passive states. The passive
states need not have small mass: their equal high/low payoffs contribute zero. -/
theorem expectedPayoffNumerator_single_read (σ : E.Strategy) (i j : I) (hji : j ≠ i)
    (ti : E.Types i) (high low : A i) (b : A j) (t0 : E.State) (ht0 : t0 i = ti)
    (c d : ℝ)
    (hread : ∀ a : E.OpponentAction i,
      E.payoff i (E.insertAction i high a) t0 - E.payoff i (E.insertAction i low a) t0 =
        c * (if a ⟨j, hji⟩ = b then 1 else 0) + d)
    (hpassive : ∀ t : E.State, t i = ti → t ≠ t0 → ∀ a : E.OpponentAction i,
      E.payoff i (E.insertAction i high a) t - E.payoff i (E.insertAction i low a) t = 0) :
    E.expectedPayoffNumerator σ i ti high - E.expectedPayoffNumerator σ i ti low =
      E.prior t0 * (c * σ j (t0 j) b + d) := by
  rw [E.expectedPayoffNumerator_sub_eq]
  rw [tsum_eq_single t0]
  · rw [if_pos ht0, E.payoffAtState_affine_read σ i j hji high low b t0 c d hread]
  · intro t ht
    split_ifs with htype
    · rw [E.payoffAtState_sub_eq_zero σ i high low t (hpassive t htype ht), mul_zero]
    · rfl

/-- Scaling a read payoff by the inverse positive probability of its active
state realizes the requested coefficient exactly in the total numerator. -/
theorem expectedPayoffNumerator_scaled_read (σ : E.Strategy) (i j : I) (hji : j ≠ i)
    (ti : E.Types i) (high low : A i) (b : A j) (t0 : E.State) (ht0 : t0 i = ti)
    (c d : ℝ) (hmass : 0 < E.prior t0)
    (hread : ∀ a : E.OpponentAction i,
      E.payoff i (E.insertAction i high a) t0 - E.payoff i (E.insertAction i low a) t0 =
        (c / E.prior t0) * (if a ⟨j, hji⟩ = b then 1 else 0) + d / E.prior t0)
    (hpassive : ∀ t : E.State, t i = ti → t ≠ t0 → ∀ a : E.OpponentAction i,
      E.payoff i (E.insertAction i high a) t - E.payoff i (E.insertAction i low a) t = 0) :
    E.expectedPayoffNumerator σ i ti high - E.expectedPayoffNumerator σ i ti low =
      c * σ j (t0 j) b + d := by
  rw [E.expectedPayoffNumerator_single_read σ i j hji ti high low b t0 ht0
    (c / E.prior t0) (d / E.prior t0) hread hpassive]
  field_simp [ne_of_gt hmass]

/-- The manuscript scales by the raw state weight before the common prior
is normalized. The total numerator then has the same positive common factor
1/W, which leaves the helper's binary best response unchanged. -/
theorem expectedPayoffNumerator_scaled_read_of_unnormalized_mass
    (σ : E.Strategy) (i j : I) (hji : j ≠ i)
    (ti : E.Types i) (high low : A i) (b : A j) (t0 : E.State) (ht0 : t0 i = ti)
    (c d ε W : ℝ) (hε : 0 < ε) (hW : 0 < W) (hprior : E.prior t0 = ε / W)
    (hread : ∀ a : E.OpponentAction i,
      E.payoff i (E.insertAction i high a) t0 - E.payoff i (E.insertAction i low a) t0 =
        (c / ε) * (if a ⟨j, hji⟩ = b then 1 else 0) + d / ε)
    (hpassive : ∀ t : E.State, t i = ti → t ≠ t0 → ∀ a : E.OpponentAction i,
      E.payoff i (E.insertAction i high a) t - E.payoff i (E.insertAction i low a) t = 0) :
    E.expectedPayoffNumerator σ i ti high - E.expectedPayoffNumerator σ i ti low =
      (c * σ j (t0 j) b + d) / W := by
  rw [E.expectedPayoffNumerator_single_read σ i j hji ti high low b t0 ht0
    (c / ε) (d / ε) hread hpassive, hprior]
  field_simp [ne_of_gt hε, ne_of_gt hW]

#print axioms payoffAtState_affine_read
#print axioms expectedPayoffNumerator_affine_reads
#print axioms expectedPayoffNumerator_scaled_read
#print axioms expectedPayoffNumerator_active_sum
#print axioms expectedPayoffNumerator_scaled_read_of_unnormalized_mass
end Elaboration
end KM
