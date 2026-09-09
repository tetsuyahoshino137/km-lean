import KM.TimeAgentFeedback
import KM.PayoffExtension

/-!
# Actual payoff extension, common-prefix beliefs, and good-type errors

Source: `260908main5.tex`, lines 554–625 and 903–930.
This module connects the constructed multilinear payoff extension to the
actual finite feedback problem. No PDE assumption is used.
-/

set_option maxHeartbeats 800000
noncomputable section
namespace KM.TimeAgentPayoff

open NoisePrior NoiseMoments TimeAgentFeedback Regularization
open scoped BigOperators

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance timeAgentPayoffDecidableEq : DecidableEq I := Classical.decEq I
local instance timeAgentPayoffCoordinateDecidableEq : DecidableEq (Coordinate I A) := Classical.decEq _
local instance timeAgentPayoffPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- The actual coordinate displacement between terminal and noiseless payoffs. -/
def coordinateError {N : ℕ} (V : StateSpace I A → StateSpace I A) (ν : ℝ)
    (x : Strategy I A N) (ω : Path I A N) (c : Coordinate I A) : ℝ :=
  V (terminalState ν x ω) c - V (Z x ω) c

/-- The source's uniform noise envelope follows from global Lipschitz V.
It holds for every behavioral profile, including every history-dependent one. -/
theorem coordinateError_bound {N : ℕ} {V : StateSpace I A → StateSpace I A}
    {L : NNReal} (hV : LipschitzWith L V) (ν : ℝ) (hν : 0 ≤ ν)
    (x : Strategy I A N) (ω : Path I A N) (c : Coordinate I A) :
    |coordinateError V ν x ω c| ≤ GoodTypes.noiseBound (L : ℝ) ν ω := by
  have hcoord := PiLp.norm_apply_le (V (terminalState ν x ω) - V (Z x ω)) c
  have hlip := hV.norm_sub_le (terminalState ν x ω) (Z x ω)
  have hstate : terminalState ν x ω - Z x ω = ν • terminalWalk ω := by
    unfold terminalState
    abel
  calc
    |coordinateError V ν x ω c| ≤ ‖V (terminalState ν x ω) - V (Z x ω)‖ := by
      simpa only [coordinateError, PiLp.sub_apply, Real.norm_eq_abs] using hcoord
    _ ≤ (L : ℝ) * ‖terminalState ν x ω - Z x ω‖ := hlip
    _ = GoodTypes.noiseBound (L : ℝ) ν ω := by
      rw [hstate, norm_smul, Real.norm_eq_abs, abs_of_nonneg hν]
      unfold GoodTypes.noiseBound
      ring

/-- A fixed-date expectation difference is the expectation of the difference. -/
theorem prefixMean_sub {N : ℕ} (t : Types I A N) (z v : Path I A N → ℝ) :
    prefixConditionalMean t z - prefixConditionalMean t v =
      prefixConditionalMean t (fun ω => z ω - v ω) := by
  unfold prefixConditionalMean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : ω ∈ prefixEvent t <;> simp [hω, mul_sub]

/-- The actual extension is equal to the true payoff polynomial on Z's blocks. -/
theorem extension_at_Z {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A)
    (heq : ∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z)
    (x : Strategy I A N) (ω : Path I A N) : V (Z x ω) = Analysis.payoffPolynomial g (Z x ω) :=
  heq _ (Z_block_simplex hN x ω)

/-- Algebraic feedback identity using the actual multilinear payoff polynomial. -/
theorem feedback_sub_polynomial_mean {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A)
    (heq : ∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z)
    (ν η : ℝ) (x : Strategy I A N) (c : Agent I A N) (a : A c.1) :
    feedback V ν η x c a -
      prefixConditionalMean c.2 (fun ω => Analysis.payoffPolynomial g (Z x ω) ⟨c.1, a⟩) =
        prefixConditionalMean c.2 (fun ω => coordinateError V ν x ω ⟨c.1, a⟩) - 2 * η * x.val c a := by
  have heqmean : prefixConditionalMean c.2
      (fun ω => Analysis.payoffPolynomial g (Z x ω) ⟨c.1, a⟩) =
      prefixConditionalMean c.2 (fun ω => V (Z x ω) ⟨c.1, a⟩) := by
    congr 1
    funext ω
    rw [extension_at_Z hN g V heq x ω]
  rw [heqmean]
  unfold feedback coordinateError
  rw [sub_right_comm, prefixMean_sub]

/-- Actual feedback is uniformly close to the true conditional polynomial
payoff at every good type. Both noise and regularization estimates are now proved. -/
theorem actual_feedback_good_bound {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) {L : NNReal} (hV : LipschitzWith L V)
    (heq : ∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z)
    (ν η s : ℝ) (hν : 0 ≤ ν) (hη : 0 ≤ η) (hs : 0 < s)
    (c : Agent I A N) (hc : c.2 ∈ GoodTypes.goodSet (L : ℝ) ν s) :
    ∀ x : Strategy I A N,
      ‖fun a => feedback V ν η x c a -
        prefixConditionalMean c.2 (fun ω => Analysis.payoffPolynomial g (Z x ω) ⟨c.1, a⟩)‖ ≤ s + 2 * η := by
  intro x
  simp_rw [feedback_sub_polynomial_mean hN g V heq]
  exact GoodTypes.good_type_simplex_feedback_norm_bound (L : ℝ) ν s η hs hη c.2 hc
    (fun x ω a => coordinateError V ν x ω ⟨c.1, a⟩) (fun x => x.val c)
    (fun x ω a => coordinateError_bound hV ν hν x ω ⟨c.1, a⟩)
    (fun x => x.property c) x

/-- The product over opponents in the prior identities is exactly the product
on the subtype of all opponents. -/
theorem opponentProduct_eq_subtype (i : I) (z : I → ℝ) :
    opponentProduct i z = ∏ j : {j : I // j ≠ i}, z j := by
  unfold opponentProduct
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [eq_self_iff_true, ite_true, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  exact if_neg j.property

/-- The actual correlated conditional distribution of all opponents' actions.
It integrates their product randomization under the common prior at one's type. -/
def opponentBelief {N : ℕ} (hN : 0 < N) (x : Strategy I A N)
    (i : I) (t : Types I A N) (b : OpponentProfile A i) : ℝ :=
  (∑ u : I → Types I A N, if u i = t then
    commonPrior N hN u * ∏ j : {j : I // j ≠ i}, x.val ⟨j, u j⟩ (b j) else 0) /
      typeMarginal I (commonPrior N hN) i t

theorem opponentBelief_eq_prefixProduct {N : ℕ} (hN : 0 < N) (x : Strategy I A N)
    (i : I) (t : Types I A N) (a : A i) (b : OpponentProfile A i) :
    opponentBelief hN x i t b =
      prefixConditionalMean t (fun ω => ∏ j : {j : I // j ≠ i}, dateBlock x ω j (b j)) := by
  let f : I → Types I A N → ℝ := fun j u => x.val ⟨j, u⟩ (combineAction i a b j)
  have hp (u : I → Types I A N) : opponentProduct i (fun j => f j (u j)) =
      ∏ j : {j : I // j ≠ i}, x.val ⟨j, u j⟩ (b j) := by
    rw [opponentProduct_eq_subtype]
    apply Finset.prod_congr rfl
    intro j _
    simp [f, combineAction, j.property]
  have hd (ω : Path I A N) : opponentProduct i (fun j => dateAverage f j ω) =
      ∏ j : {j : I // j ≠ i}, dateBlock x ω j (b j) := by
    rw [opponentProduct_eq_subtype]
    apply Finset.prod_congr rfl
    intro j _
    simp [dateAverage, dateBlock, f, combineAction, j.property]
  have h := conditional_opponent_product_identity hN i t f
  simp_rw [hp, hd] at h
  exact h

/-- The conditional belief really is a probability on full opponent profiles. -/
theorem opponentBelief_probability {N : ℕ} (hN : 0 < N) (x : Strategy I A N)
    (i : I) (t : Types I A N) : IsProbability (opponentBelief hN x i t) := by
  have hm : 0 < typeMarginal I (commonPrior N hN) i t := prior_positive_marginal hN i t
  have hprod (u : I → Types I A N) :
      IsProbability (fun b : OpponentProfile A i => ∏ j : {j : I // j ≠ i}, x.val ⟨j, u j⟩ (b j)) :=
    by
      constructor
      · intro b
        exact Finset.prod_nonneg (fun j _ => (x.property ⟨j, u j⟩).1 (b j))
      · rw [← Fintype.prod_sum]
        simp only [fun j => (x.property ⟨j, u j⟩).2, Finset.prod_const_one]
  constructor
  · intro b
    unfold opponentBelief
    apply div_nonneg _ hm.le
    apply Finset.sum_nonneg
    intro u _
    split_ifs
    · exact mul_nonneg ((commonPrior N hN).nonneg u) ((hprod u).1 b)
    · exact le_rfl
  · unfold opponentBelief
    rw [← Finset.sum_div, Finset.sum_comm]
    have hnum : (∑ u : I → Types I A N, ∑ b : OpponentProfile A i,
        if u i = t then commonPrior N hN u * ∏ j : {j : I // j ≠ i}, x.val ⟨j, u j⟩ (b j) else 0) =
        typeMarginal I (commonPrior N hN) i t := by
      unfold typeMarginal DiscreteProb.eventMass
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u i = t
      · simp only [if_pos hu, ← Finset.mul_sum, (hprod u).2, mul_one, Set.mem_setOf_eq]
      · simp [hu]
    rw [hnum, div_self hm.ne']

/-- The genuine G_i q_i payoff vector, with a joint (possibly correlated) opponent belief. -/
def baseEvaluation {N : ℕ} (hN : 0 < N) (g : BaseGame I A) (x : Strategy I A N)
    (i : I) (t : Types I A N) (a : A i) : ℝ :=
  ∑ b : OpponentProfile A i, g i (combineAction i a b) * opponentBelief hN x i t b

/-- The exact actual-prior identity Gq = E[payoffPolynomial(Z) | prefix]. -/
theorem baseEvaluation_eq_polynomial_mean {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (x : Strategy I A N) (i : I) (t : Types I A N) (a : A i) :
    baseEvaluation hN g x i t a =
      prefixConditionalMean t (fun ω => Analysis.payoffPolynomial g (Z x ω) ⟨i, a⟩) := by
  unfold baseEvaluation
  simp_rw [opponentBelief_eq_prefixProduct hN x i t a]
  rw [prefixConditionalMean_sum]
  rfl

/-- The final source estimate is now stated for actual w−Gq, with no
pathwise-noise or prior-identity hypothesis left to discharge. -/
theorem actual_feedback_sub_Gq_good_bound {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) {L : NNReal} (hV : LipschitzWith L V)
    (heq : ∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z)
    (ν η s : ℝ) (hν : 0 ≤ ν) (hη : 0 ≤ η) (hs : 0 < s)
    (c : Agent I A N) (hc : c.2 ∈ GoodTypes.goodSet (L : ℝ) ν s) :
    ∀ x : Strategy I A N,
      ‖fun a => feedback V ν η x c a - baseEvaluation hN g x c.1 c.2 a‖ ≤ s + 2 * η := by
  intro x
  simp_rw [baseEvaluation_eq_polynomial_mean]
  exact actual_feedback_good_bound hN g V hV heq ν η s hν hη hs c hc x

/-- A payoff extension and global constant can be chosen from g before N,
noise scale, regularization, or tolerance. Every resulting finite problem has
an equilibrium and the actual strategy-independent good-set/payoff estimates. -/
theorem exists_fixed_extension_all_finite_problems [∀ i, Nonempty (A i)] (g : BaseGame I A) :
    ∃ (V : StateSpace I A → StateSpace I A) (L : NNReal),
      0 < L ∧ LipschitzWith L V ∧
      (∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z) ∧
      ∀ (N : ℕ) (hN : 0 < N) (ν η s : ℝ), 0 ≤ ν → 0 ≤ η → 0 < s →
        (∃ x : Strategy I A N, IsFeedbackEquilibrium V ν η x) ∧
        (1 - (Fintype.card I : ℝ) * (L : ℝ) * ν * Real.sqrt (Fintype.card (Coordinate I A)) / s ≤
          (commonPrior N hN).eventMass (GoodTypes.allGood (I := I) (D := Coordinate I A) (L : ℝ) ν s)) ∧
        (∀ (c : Agent I A N), c.2 ∈ GoodTypes.goodSet (L : ℝ) ν s → ∀ x : Strategy I A N,
          ‖fun a => feedback V ν η x c a - baseEvaluation hN g x c.1 c.2 a‖ ≤ s + 2 * η) := by
  obtain ⟨V, _hVSmooth, _hVSupport, heq, ⟨L, hL, hLip⟩, _hDerivatives⟩ :=
    Analysis.exists_payoff_extension g
  refine ⟨V, L, hL, hLip, heq, ?_⟩
  intro N hN ν η s hν hη hs
  refine ⟨feedback_equilibrium_exists hN V hLip.continuous ν η, ?_, ?_⟩
  · exact GoodTypes.allGood_mass_ge hN (L : ℝ) ν s L.coe_nonneg hν hs
  · intro c hc x
    exact actual_feedback_sub_Gq_good_bound hN g V hLip heq ν η s hν hη hs c hc x

end KM.TimeAgentPayoff
