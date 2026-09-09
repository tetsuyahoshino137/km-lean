import KM.GateNetworkEquilibrium
import KM.GateNetworkEvaluation

/-! An actual finite feedforward clipped affine network with arbitrary small
raw auxiliary mass and an independently prescribed output-block mass. -/
noncomputable section
namespace KM.GateNetwork
open scoped BigOperators
local instance networkRealizationPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance networkRealizationBoolDecidableEq : DecidableEq Bool := Classical.decEq Bool
variable {S T A B : Type} {M : ℕ}
  [Fintype S] [Fintype T] [Fintype A] [Fintype B]
variable (p : DiscreteProb (S × T)) (recipient : S) (last : Fin M)
  (hS : ∀ s, ∃ t, 0 < p (s,t)) (hT : ∀ t, ∃ s, 0 < p (s,t))
  (g : BaseGame Bool (Actions A B)) (N : Specification T B M)
  (Rhigh Rlow : A) (Chigh Clow : B) (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

/-- Every node has the recursively evaluated circuit value at every BNE.
The inputs here are all coordinates of original types of the output's owner. -/
theorem every_bne_evaluates (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy)
    (hσ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).IsBNE σ) :
    (fun n => σ true (.inr n) Chigh) = N.eval (fun t b => σ true (.inl t) b) :=
  N.eq_eval_of_gate_equations _ _
    (every_bne_gate p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv hR hC σ hσ)

theorem every_bne_output_support (hC : Chigh ≠ Clow)
    (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy)
    (hσ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).IsBNE σ)
    (n : Fin M) :
    ∀ a, a ≠ Chigh → a ≠ Clow → σ true (.inr n) a = 0 := by
  apply (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).bne_unused_action_zero
    hσ true (.inr n) Chigh Clow
  intro a hah hal
  apply ((game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).interimPayoff_lt_iff_numerator_lt
    σ true (.inr n) a Clow).mpr
  rw [output_numerator p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ n a,
    output_numerator p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv σ n Clow]
  simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hC), ↓reduceIte]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hr) (totalWeight_pos hr hv)

theorem every_bne_output_low (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy)
    (hσ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).IsBNE σ)
    (n : Fin M) :
    σ true (.inr n) Clow = 1-N.eval (fun t b => σ true (.inl t) b) n := by
  rw [(game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).low_probability_eq_one_sub_high
    true (.inr n) Chigh Clow hC
    (every_bne_output_support p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv hC σ hσ n)]
  rw [congrFun (every_bne_evaluates p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv hR hC σ hσ) n]

theorem old_prior (st : S × T) :
    (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).prior
      (observe recipient last (.inl st)) = p st / totalWeight T M r varpi :=
  prior_at_atom p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv (.inl st)

theorem output_prior :
    (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).prior
      (observe recipient last outputAtom) = varpi / totalWeight T M r varpi :=
  prior_at_atom p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv outputAtom

/-- All read and internal states, including coefficient-zero pairs, are counted. -/
theorem auxiliary_prior :
    (∑ n, ∑ t, (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).prior
      (observe recipient last (readAtom n t))) +
    (∑ n, ∑ j, (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).prior
      (observe recipient last (pairAtom n j))) =
      (auxiliaryCount T M : ℝ)*r / totalWeight T M r varpi := by
  simp_rw [prior_at_atom p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv]
  simp only [readAtom, pairAtom, rawWeight, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, auxiliaryCount, Nat.cast_add, Nat.cast_mul]
  ring

/-- The finite-network component of the actuator, with a separately prescribed
raw output mass. No payoff equations, normality, or BNE existence are assumed.
The two action pairs and positive original marginals are the input data. -/
theorem exists_small_network (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (q : ℝ) (hq : 0 < q), (auxiliaryCount T M : ℝ)*q < τ ∧
      let E := game p recipient last hS hT g N Rhigh Rlow Chigh Clow q varpi hq hv
      E.IsFinite ∧
      (∀ s : S, E.IsNormal g false (.inl s)) ∧
      (∀ t : T, E.IsNormal g true (.inl t)) ∧
      (∀ st : S × T, E.prior (observe recipient last (.inl st)) =
        p st / totalWeight T M q varpi) ∧
      E.prior (observe recipient last outputAtom) = varpi / totalWeight T M q varpi ∧
      (∑ n, ∑ t, E.prior (observe recipient last (readAtom n t))) +
        (∑ n, ∑ j, E.prior (observe recipient last (pairAtom n j))) =
          (auxiliaryCount T M : ℝ)*q / totalWeight T M q varpi ∧
      (∃ σ : E.Strategy, E.IsBNE σ) ∧
      (∀ σ : E.Strategy, E.IsBNE σ →
        (fun n => σ true (.inr n) Chigh) = N.eval (fun t b => σ true (.inl t) b)) ∧
      (∀ σ : E.Strategy, E.IsBNE σ → ∀ n a,
        a ≠ Chigh → a ≠ Clow → σ true (.inr n) a = 0) := by
  let q : ℝ := τ/(2*((auxiliaryCount T M : ℝ)+1))
  have hden : 0 < 2*((auxiliaryCount T M : ℝ)+1) := by positivity
  have hq : 0 < q := div_pos hτ hden
  have hsmall : (auxiliaryCount T M : ℝ)*q < τ := by
    dsimp [q]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    have hc : (0 : ℝ) ≤ auxiliaryCount T M := Nat.cast_nonneg _
    nlinarith
  refine ⟨q, hq, hsmall, ?_⟩
  dsimp only
  exact ⟨game_finite p recipient last hS hT g N Rhigh Rlow Chigh Clow q varpi hq hv,
    (fun s => original_normal p recipient last hS hT g N Rhigh Rlow Chigh Clow q varpi hq hv false s),
    (fun t => original_normal p recipient last hS hT g N Rhigh Rlow Chigh Clow q varpi hq hv true t),
    old_prior p recipient last hS hT g N Rhigh Rlow Chigh Clow q varpi hq hv,
    output_prior p recipient last hS hT g N Rhigh Rlow Chigh Clow q varpi hq hv,
    auxiliary_prior p recipient last hS hT g N Rhigh Rlow Chigh Clow q varpi hq hv,
    game_bne_exists p recipient last hS hT g N Rhigh Rlow Chigh Clow q varpi hq hv,
    every_bne_evaluates p recipient last hS hT g N Rhigh Rlow Chigh Clow q varpi hq hv hR hC,
    every_bne_output_support p recipient last hS hT g N Rhigh Rlow Chigh Clow q varpi hq hv hC⟩

#print axioms exists_small_network
#print axioms every_bne_evaluates
#print axioms every_bne_output_low
end KM.GateNetwork
