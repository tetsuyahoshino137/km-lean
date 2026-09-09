import KM.ManyGateEquilibrium
import KM.ManyGateEvaluation
import KM.ManyGateFillers

/-! An actual finite feedforward clipped affine network with arbitrary small
raw auxiliary mass and an independently prescribed output-block mass. -/
noncomputable section
namespace KM.ManyGateNetwork
open scoped BigOperators
local instance networkRealizationPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type} [Fintype I] {O A : I → Type} {M : ℕ}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance manyRealizationIndexDecidableEq : DecidableEq I := Classical.decEq I
variable (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) (last : Fin M)
  (g : BaseGame I A) (N : Specification O A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

/-- Every node has the recursively evaluated circuit value at every BNE.
The inputs here are all original coordinates owned by any player other than R. -/
theorem every_bne_evaluates (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (hσ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).IsBNE σ) :
    (fun n => σ C (outputType R C hRC recipient last n) Chigh) = N.eval (fun s b => σ s.1 (originalType p hO R C recipient last s.1 s.2) b) :=
  N.eq_eval_of_gate_equations _ _
    (every_bne_gate p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv hR hC σ hσ)

theorem every_bne_output_support (hC : Chigh ≠ Clow)
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (hσ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).IsBNE σ)
    (n : Fin M) :
    ∀ a, a ≠ Chigh → a ≠ Clow → σ C (outputType R C hRC recipient last n) a = 0 := by
  apply (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).bne_unused_action_zero
    hσ C (outputType R C hRC recipient last n) Chigh Clow
  intro a hah hal
  apply ((game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).interimPayoff_lt_iff_numerator_lt
    σ C (outputType R C hRC recipient last n) a Clow).mpr
  rw [output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n a,
    output_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ n Clow]
  simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hC), ↓reduceIte]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hr) (totalWeight_pos hr hv)

theorem every_bne_output_low (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (hσ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).IsBNE σ)
    (n : Fin M) :
    σ C (outputType R C hRC recipient last n) Clow = 1-N.eval (fun s b => σ s.1 (originalType p hO R C recipient last s.1 s.2) b) n := by
  rw [(game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).low_probability_eq_one_sub_high
    C (outputType R C hRC recipient last n) Chigh Clow hC
    (every_bne_output_support p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv hC σ hσ n)]
  rw [congrFun (every_bne_evaluates p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv hR hC σ hσ) n]

include hRC in
theorem old_prior (st : ∀ i, O i) :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).prior
      (observation R C recipient last (.inl st)) = p st / totalWeight O R M r varpi :=
  prior_at_atom p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv (.inl st)

include hRC in
theorem output_prior :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).prior
      (observation R C recipient last (.inr outputExtra)) = varpi / totalWeight O R M r varpi :=
  prior_at_atom p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv (.inr outputExtra)

include hRC in
/-- All read and internal states, including coefficient-zero pairs, are counted. -/
theorem auxiliary_prior :
    (∑ n, ∑ t, (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).prior
      (observation R C recipient last (.inr (readExtra n t)))) +
    (∑ n, ∑ j, (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).prior
      (observation R C recipient last (.inr (pairExtra n j)))) =
      (auxiliaryCount O R M : ℝ)*r / totalWeight O R M r varpi := by
  simp_rw [prior_at_atom p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv]
  simp only [readExtra, pairExtra, rawWeight, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, auxiliaryCount, Nat.cast_add, Nat.cast_mul]
  ring

/-- Arbitrary finite-player network with no added strategic players, all
original types exactly normal, all fillers committed, and arbitrary small raw
auxiliary mass. Controller-owned original coordinates require a later probe
construction and are excluded explicitly from `Source O R`. -/
theorem exists_small_network (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (q : ℝ) (hq : 0 < q), (auxiliaryCount O R M : ℝ)*q < τ ∧
      let E := game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv
      E.IsFinite ∧
      (∀ i t, E.IsNormal g i (originalType p hO R C recipient last i t)) ∧
      (∀ st : ∀ i, O i, E.prior (observation R C recipient last (.inl st)) =
        p st / totalWeight O R M q varpi) ∧
      E.prior (observation R C recipient last (.inr outputExtra)) = varpi / totalWeight O R M q varpi ∧
      (∑ n, ∑ s, E.prior (observation R C recipient last (.inr (readExtra n s)))) +
        (∑ n, ∑ j, E.prior (observation R C recipient last (.inr (pairExtra n j)))) =
          (auxiliaryCount O R M : ℝ)*q / totalWeight O R M q varpi ∧
      (∃ σ : E.Strategy, E.IsBNE σ) ∧
      (∀ σ : E.Strategy, E.IsBNE σ →
        (fun n => σ C (outputType R C hRC recipient last n) Chigh) =
          N.eval (fun s b => σ s.1 (originalType p hO R C recipient last s.1 s.2) b)) ∧
      (∀ σ : E.Strategy, E.IsBNE σ → ∀ n a,
        a ≠ Chigh → a ≠ Clow → σ C (outputType R C hRC recipient last n) a = 0) ∧
      (∀ σ : E.Strategy, E.IsBNE σ → ∀ s i
        (hf : rawObserve R C recipient last (.inr s) i = .inr (.inr s)),
        σ i (fillerType R C recipient last s i hf) (fillerAction i) = 1) := by
  let q : ℝ := τ/(2*((auxiliaryCount O R M : ℝ)+1))
  have hden : 0 < 2*((auxiliaryCount O R M : ℝ)+1) := by positivity
  have hq : 0 < q := div_pos hτ hden
  have hsmall : (auxiliaryCount O R M : ℝ)*q < τ := by
    dsimp [q]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    have hc : (0 : ℝ) ≤ auxiliaryCount O R M := Nat.cast_nonneg _
    nlinarith
  refine ⟨q, hq, hsmall, ?_⟩
  dsimp only
  exact ⟨game_finite p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv,
    original_normal p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv,
    old_prior p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv,
    output_prior p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv,
    auxiliary_prior p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv,
    game_bne_exists p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv,
    every_bne_evaluates p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv hR hC,
    every_bne_output_support p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv hC,
    every_bne_filler_committed p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction q varpi hq hv⟩

#print axioms exists_small_network
#print axioms every_bne_evaluates
#print axioms every_bne_output_low
end KM.ManyGateNetwork
