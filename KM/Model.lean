import Mathlib

/-!
# The exact product-type model of 260908main5.tex, Section 1

The player and action sets are parameters of every elaboration.  Additional
types therefore never introduce additional strategic players.  This module
contains definitions and probability identities, not an existence theorem for
Bayesian Nash equilibria.
-/

noncomputable section

open scoped BigOperators

namespace KM

/-- A real-valued probability mass function.  Countability is imposed on the
type spaces in `Elaboration`; finite mixed actions use the same representation. -/
structure DiscreteProb (Ω : Type) where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  summable_mass : Summable mass
  total : ∑' ω, mass ω = 1

namespace DiscreteProb

instance {Ω : Type} : CoeFun (DiscreteProb Ω) (fun _ => Ω → ℝ) := ⟨mass⟩

def eventMass {Ω : Type} (p : DiscreteProb Ω) (s : Set Ω) : ℝ := by
  classical
  exact ∑' ω, if ω ∈ s then p ω else 0

theorem eventMass_nonneg {Ω : Type} (p : DiscreteProb Ω) (s : Set Ω) :
    0 ≤ p.eventMass s := by
  classical
  exact tsum_nonneg (fun ω => by split_ifs <;> simp_all [p.nonneg])

theorem eventMass_summable {Ω : Type} (p : DiscreteProb Ω) (s : Set Ω) :
    Summable (s.indicator p.mass) := by
  classical
  exact Summable.of_nonneg_of_le
    (fun ω => by simp only [Set.indicator]; split_ifs <;> simp_all [p.nonneg])
    (fun ω => by simp only [Set.indicator]; split_ifs <;> simp_all [p.nonneg])
    p.summable_mass

theorem eventMass_le_one {Ω : Type} (p : DiscreteProb Ω) (s : Set Ω) :
    p.eventMass s ≤ 1 := by
  classical
  rw [← p.total]
  apply Summable.tsum_le_tsum _ (p.eventMass_summable s) p.summable_mass
  intro ω
  simp only [Set.indicator]
  split_ifs <;> simp_all [p.nonneg]

theorem mass_le_one {Ω : Type} (p : DiscreteProb Ω) (ω : Ω) : p ω ≤ 1 := by
  rw [← p.total]
  exact p.summable_mass.le_tsum ω (fun _ _ => p.nonneg _)

theorem finite_total {Ω : Type} [Fintype Ω] (p : DiscreteProb Ω) :
    ∑ ω, p ω = 1 := by
  simpa only [tsum_fintype] using p.total

theorem mixture_summable {Ω B : Type} [Fintype B]
    (p : DiscreteProb Ω) (q : Ω → DiscreteProb B) (b : B) :
    Summable (fun ω => p ω * q ω b) := by
  exact Summable.of_nonneg_of_le
    (fun ω => mul_nonneg (p.nonneg ω) ((q ω).nonneg b))
    (fun ω => mul_le_of_le_one_right (p.nonneg ω) ((q ω).mass_le_one b))
    p.summable_mass

/-- Averaging a finite probability kernel against a countable common prior. -/
def mixture {Ω B : Type} [Fintype B]
    (p : DiscreteProb Ω) (q : Ω → DiscreteProb B) : DiscreteProb B := by
  classical
  refine ⟨fun b => ∑' ω, p ω * q ω b,
    fun b => tsum_nonneg (fun ω => mul_nonneg (p.nonneg ω) ((q ω).nonneg b)),
    (hasSum_fintype _).summable, ?_⟩
  rw [tsum_fintype, ← Summable.tsum_finsetSum
    (fun b (_ : b ∈ Finset.univ) => mixture_summable p q b)]
  calc
    (∑' ω, ∑ b, p ω * q ω b) = ∑' ω, p ω := by
      congr 1
      funext ω
      rw [← Finset.mul_sum, (q ω).finite_total, mul_one]
    _ = 1 := p.total

end DiscreteProb

variable (I : Type) (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]

local instance modelDecidableEq : DecidableEq I := Classical.decEq I

abbrev ActionProfile := ∀ i, A i

abbrev BaseGame := I → ActionProfile I A → ℝ

/-- Product randomization conditional on one full type profile. -/
def independentAction (p : ∀ i, DiscreteProb (A i)) :
    DiscreteProb (ActionProfile I A) := by
  classical
  refine ⟨fun a => ∏ i, p i (a i),
    fun a => Finset.prod_nonneg (fun i _ => (p i).nonneg (a i)),
    (hasSum_fintype _).summable, ?_⟩
  rw [tsum_fintype, ← Fintype.prod_sum]
  simp only [DiscreteProb.finite_total, Finset.prod_const_one]

def typeMarginal {T : I → Type} (p : DiscreteProb (∀ i, T i))
    (i : I) (tᵢ : T i) : ℝ :=
  p.eventMass {t | t i = tᵢ}

/-- Definition `def:elaboration`.  The common payoff bound is internal to
this one elaboration.  It is not a bound on a family of elaborations. -/
structure Elaboration where
  Types : I → Type
  countable_types : ∀ i, Countable (Types i)
  prior : DiscreteProb (∀ i, Types i)
  positive_marginal : ∀ i tᵢ, 0 < typeMarginal I prior i tᵢ
  payoff : I → ActionProfile I A → (∀ i, Types i) → ℝ
  payoff_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ i a t, |payoff i a t| ≤ M

attribute [instance] Elaboration.countable_types

/-- With finitely many players, the internal common bound in the structure
is equivalent to bounding each player's payoff table separately. -/
theorem internal_payoff_bound_iff {T : Type}
    (u : I → ActionProfile I A → T → ℝ) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ i a t, |u i a t| ≤ M) ↔
      ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ a t, |u i a t| ≤ M := by
  constructor
  · rintro ⟨M, hM, hu⟩ i
    exact ⟨M, hM, hu i⟩
  · intro h
    choose M hM hu using h
    refine ⟨∑ i, M i, Finset.sum_nonneg (fun i _ => hM i), ?_⟩
    intro i a t
    exact (hu i a t).trans
      (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i))

namespace Elaboration

variable {I A} (E : Elaboration I A)

abbrev State := ∀ i, E.Types i

def IsFinite : Prop := ∀ i, Finite (E.Types i)

abbrev Strategy := ∀ i, E.Types i → DiscreteProb (A i)

def marginal (i : I) (tᵢ : E.Types i) : ℝ := typeMarginal I E.prior i tᵢ

/-- `eq:exact_normality`: every supported state containing this type and
every full action profile are quantified.  Added states are included. -/
def IsNormal (g : BaseGame I A) (i : I) (tᵢ : E.Types i) : Prop :=
  ∀ (t : E.State), t i = tᵢ → 0 < E.prior t →
    ∀ a : ActionProfile I A, E.payoff i a t = g i a

def IsEpsilonElaboration (g : BaseGame I A) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ 1 - ε ≤ E.prior.eventMass {t | ∀ i, E.IsNormal g i (t i)}

abbrev OpponentAction (E : Elaboration I A) (i : I) :=
  ∀ j : {j : I // j ≠ i}, A j

def insertAction (i : I) (b : A i) (a : E.OpponentAction i) :
    ActionProfile I A := by
  classical
  intro j
  exact if h : j = i then h.symm ▸ b else a ⟨j, h⟩

/-- Opponents' independent randomizations at a fixed complete state. -/
def payoffAtState (σ : E.Strategy) (i : I) (b : A i) (t : E.State) : ℝ := by
  classical
  exact ∑ a : E.OpponentAction i,
    (∏ j : {j : I // j ≠ i}, σ j (t j) (a j)) *
    E.payoff i (E.insertAction i b a) t

def interimNumerator (σ : E.Strategy) (i : I) (tᵢ : E.Types i)
    (b : A i) (t : E.State) : ℝ := by
  classical
  exact if t i = tᵢ then E.prior t * E.payoffAtState σ i b t else 0

/-- Conditional pure-action payoff.  Only opponents' behavior appears in
the product, and the type's strictly positive marginal normalizes the prior. -/
def interimPayoff (σ : E.Strategy) (i : I) (tᵢ : E.Types i) (b : A i) : ℝ :=
  (∑' t : E.State, E.interimNumerator σ i tᵢ b t) / E.marginal i tᵢ

theorem payoffAtState_abs_le (σ : E.Strategy) (i : I) (b : A i) (t : E.State)
    {M : ℝ} (hM : ∀ a, |E.payoff i a t| ≤ M) :
    |E.payoffAtState σ i b t| ≤ M := by
  classical
  let q := independentAction {j : I // j ≠ i} (fun j => A j)
    (fun j => σ j (t j))
  change |∑ a, q a * E.payoff i (E.insertAction i b a) t| ≤ M
  calc
    |∑ a, q a * E.payoff i (E.insertAction i b a) t| ≤
        ∑ a, |q a * E.payoff i (E.insertAction i b a) t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, q a * |E.payoff i (E.insertAction i b a) t| := by
      apply Finset.sum_congr rfl
      intro a _
      rw [abs_mul, abs_of_nonneg (q.nonneg a)]
    _ ≤ ∑ a, q a * M := Finset.sum_le_sum
      (fun a _ => mul_le_mul_of_nonneg_left (hM _) (q.nonneg a))
    _ = M := by rw [← Finset.sum_mul, q.finite_total, one_mul]

/-- The countable expectation used for BNE is absolutely convergent.
Thus the definition never exploits the default value of an undefined tsum. -/
theorem interimNumerator_summable (σ : E.Strategy) (i : I)
    (tᵢ : E.Types i) (b : A i) : Summable (E.interimNumerator σ i tᵢ b) := by
  classical
  obtain ⟨M, hM, hbound⟩ := E.payoff_bounded
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun t => norm_nonneg _) _
    (E.prior.summable_mass.mul_right M)
  intro t
  unfold interimNumerator
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (E.prior.nonneg t)]
    exact mul_le_mul_of_nonneg_left
      (E.payoffAtState_abs_le σ i b t (hbound i · t)) (E.prior.nonneg t)
  · simpa using mul_nonneg (E.prior.nonneg t) hM

/-- In an ordinary Bayesian game a player's interim pure-action payoff
vector is unchanged by changing only that player's strategy. -/
theorem interimPayoff_eq_of_opponents_eq (σ σ' : E.Strategy) (i : I)
    (h : ∀ j, j ≠ i → σ j = σ' j) (tᵢ : E.Types i) (b : A i) :
    E.interimPayoff σ i tᵢ b = E.interimPayoff σ' i tᵢ b := by
  classical
  have hstate (t : E.State) : E.payoffAtState σ i b t = E.payoffAtState σ' i b t := by
    unfold payoffAtState
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [h j j.property]
  unfold interimPayoff
  congr 1
  apply tsum_congr
  intro t
  simp only [interimNumerator, hstate]

/-- Type-by-type support on maximizers of the fixed interim payoff vector. -/
def IsBNE (σ : E.Strategy) : Prop :=
  ∀ i tᵢ b, 0 < σ i tᵢ b →
    ∀ c, E.interimPayoff σ i tᵢ c ≤ E.interimPayoff σ i tᵢ b

/-- `eq:action_distribution`: the ex ante distribution over all states,
including every additional state. -/
def outcomeMass (σ : E.Strategy) (a : ActionProfile I A) : ℝ :=
  ∑' t : E.State, E.prior t * ∏ i, σ i (t i) (a i)

def outcome (σ : E.Strategy) : DiscreteProb (ActionProfile I A) :=
  E.prior.mixture (fun t => independentAction I A (fun i => σ i (t i)))

theorem outcome_eq (σ : E.Strategy) (a : ActionProfile I A) :
    E.outcome σ a = E.outcomeMass σ a := rfl

theorem outcome_nonneg (σ : E.Strategy) (a : ActionProfile I A) :
    0 ≤ E.outcomeMass σ a := (E.outcome σ).nonneg a

theorem outcome_total (σ : E.Strategy) : ∑ a, E.outcomeMass σ a = 1 :=
  (E.outcome σ).finite_total

end Elaboration

end KM
