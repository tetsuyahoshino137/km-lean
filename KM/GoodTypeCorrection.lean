import KM.BeliefCoordinates
import KM.DirectBeliefCorrectionProof

/-!
# Continuous belief correction at actual good types

Source: `260908main5.tex`, lines 1440–1459, with joint opponent profiles
as in lines 894–920. The constants are chosen from the base game before
the finite prior, date number, or type space is introduced. This constructs
correction distributions, not an actuator or an elaboration realizing them.
-/

set_option maxHeartbeats 800000
noncomputable section
namespace KM.GoodTypeCorrection

open scoped BigOperators ContDiff
open TimeAgentFeedback TimeAgentPayoff BeliefCoordinates Geometry

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance goodTypeCorrectionDecidableEq : DecidableEq I := Classical.decEq I
local instance goodTypeCorrectionCoordinateDecidableEq : DecidableEq (Coordinate I A) := Classical.decEq _
local instance goodTypeCorrectionPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- The conclusion of Direct Belief Correction for one fixed error and mass. -/
def CorrectionAt {m k : ℕ} (G : PayoffMatrix m k) (κ lam : ℝ) : Prop :=
  ∃ R : simplex k × errorBall m κ → simplex k,
    Continuous R ∧
    (∀ q e, maximizers (interimPayoff G (mixture q.val (R (q, e)).val lam)) =
      maximizers (fun a => interimPayoff G q.val a + e.val a)) ∧
    (∀ q e, e.val = 0 → R (q, e) = q) ∧
    (∀ q e c, q.val c = 0 → (R (q, e)).val c = 0)

/-- Uniform constants depend only on the finite base game. In particular,
the statement quantifies over every κ and mass after selecting C and κ₀. -/
theorem generic_uniform_constants [∀ i, Nonempty (A i)] (g : BaseGame I A)
    (hg : g ∉ exceptionalGames) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ C * κ₀ ≤ 1 / 2 ∧
      ∀ (i : I) (κ : ℝ), 0 < κ → κ < κ₀ →
        ∀ lam : ℝ, 2 * C * κ ≤ lam → CorrectionAt (gameMatrix g i) κ lam := by
  have hall (i : I) : DirectBeliefCorrectionAt (gameMatrix g i) :=
    directBeliefCorrectionStatement_proved _ _ (Fintype.card_pos) (Fintype.card_pos)
      (gameMatrix g i) (generic_local_exclusions hg i).1
  choose r C hr hC hR using hall
  let Cmax : ℝ := 1 + ∑ i, C i
  have hCsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  have hCmax : 0 < Cmax := by dsimp [Cmax]; linarith
  have hCi (i : I) : C i ≤ Cmax := by
    have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hC j).le)
      (Finset.mem_univ i)
    dsimp [Cmax]
    linarith
  have hsmall : ∀ s : Finset I, ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ < r i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨δ, hδ, hs⟩ := ih
      refine ⟨min δ (r i / 2), lt_min hδ (half_pos (hr i)), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (min_le_right _ _).trans_lt (by linarith [hr j])
      · exact (min_le_left _ _).trans_lt (hs j hj)
  obtain ⟨δ, hδ, hδr⟩ := hsmall Finset.univ
  let κ₀ := min δ (1 / (2 * Cmax))
  have hκ₀ : 0 < κ₀ := lt_min hδ (by positivity)
  have hbudget : Cmax * κ₀ ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right δ (1 / (2 * Cmax))) hCmax.le
    have heq : Cmax * (1 / (2 * Cmax)) = 1 / 2 := by field_simp
    exact hmul.trans_eq heq
  refine ⟨κ₀, Cmax, hκ₀, hCmax, hbudget, ?_⟩
  intro i κ hκ hk lam hlam
  apply hR i κ hκ
  · exact hk.trans ((min_le_left _ _).trans_lt (hδr i (Finset.mem_univ i)))
  · have h₁ := mul_le_mul_of_nonneg_right (hCi i) hκ.le
    have h₂ := mul_le_mul_of_nonneg_left hk.le hCmax.le
    exact h₁.trans (h₂.trans hbudget)
  · exact (by nlinarith [hCi i] : 2 * C i * κ ≤ 2 * Cmax * κ).trans hlam

/-- Original-action evaluation under a full, possibly correlated opponent law. -/
def evaluateBelief (g : BaseGame I A) (i : I) (q : OpponentProfile A i → ℝ)
    (a : A i) : ℝ := ∑ b, g i (combineAction i a b) * q b

def beliefMixture {B : Type*} (q r : B → ℝ) (lam : ℝ) : B → ℝ :=
  fun b => (q b + lam * r b) / (1 + lam)

def bestReplies {B : Type*} (v : B → ℝ) : Set B := {a | ∀ b, v b ≤ v a}

/-- The source's canonical choice λ = 2 C κ is positive and at most one. -/
theorem canonical_mass_bounds {C κ κ₀ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hsmall : κ < κ₀) (hbudget : C * κ₀ ≤ 1 / 2) :
    0 < 2 * C * κ ∧ 2 * C * κ ≤ 1 := by
  constructor
  · positivity
  · nlinarith [mul_lt_mul_of_pos_left hsmall hC]

theorem beliefMixture_probability {B : Type*} [Fintype B] {q r : B → ℝ}
    (hq : IsProbability q) (hr : IsProbability r) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsProbability (beliefMixture q r lam) := by
  constructor
  · intro b
    exact div_nonneg (add_nonneg (hq.1 b) (mul_nonneg hlam (hr.1 b))) (by linarith)
  · simp only [beliefMixture, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      hq.2, hr.2, mul_one]
    exact div_self (by linarith)

/-- Apply one established geometric correction to the actual good-type data.
All probability, continuity, and error-ball facts are derived from the prior. -/
theorem actual_good_type_correction {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) {L : NNReal} (hV : LipschitzWith L V)
    (heq : ∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z)
    (ν η s : ℝ) (hν : 0 ≤ ν) (hη : 0 ≤ η) (hs : 0 < s)
    (i : I) (t : Types I A N) (ht : t ∈ GoodTypes.goodSet (L : ℝ) ν s)
    (lam : ℝ) (hlam : 0 ≤ lam) (hR : CorrectionAt (gameMatrix g i) (s + 2 * η) lam) :
    ∃ r : Strategy I A N → OpponentProfile A i → ℝ,
      Continuous r ∧
      (∀ x, IsProbability (r x)) ∧
      (∀ x b, opponentBelief hN x i t b = 0 → r x b = 0) ∧
      (∀ x, IsProbability (beliefMixture (opponentBelief hN x i t) (r x) lam)) ∧
      (∀ x, bestReplies (evaluateBelief g i (beliefMixture (opponentBelief hN x i t) (r x) lam)) =
        bestReplies (feedback V ν η x ⟨i, t⟩)) ∧
      (∀ x, feedback V ν η x ⟨i, t⟩ = baseEvaluation hN g x i t →
        r x = opponentBelief hN x i t) := by
  obtain ⟨R, hRc, hBR, hzero, hsupport⟩ := hR
  let input := goodCorrectionInput hN g V hV heq ν η s hν hη hs i t ht
  let r : Strategy I A N → OpponentProfile A i → ℝ :=
    fun x => opponentVector i (R (input x)).val
  have hrcont : Continuous r := (opponentVector_continuous i).comp
    (continuous_subtype_val.comp (hRc.comp (goodCorrectionInput_continuous hN g V hV heq ν η s hν hη hs i t ht)))
  have hrprob (x : Strategy I A N) : IsProbability (r x) :=
    opponentVector_probability i (R (input x)).property
  refine ⟨r, hrcont, hrprob, ?_, ?_, ?_, ?_⟩
  · intro x
    apply opponentVector_preserves_zeros hN x i t
    exact hsupport (input x).1 (input x).2
  · intro x
    exact beliefMixture_probability (opponentBelief_probability hN x i t) (hrprob x) hlam
  · intro x
    have h := hBR (input x).1 (input x).2
    have heval : interimPayoff (gameMatrix g i)
        (mixture (input x).1.val (R (input x)).val lam) =
        actionVector i (evaluateBelief g i
          (beliefMixture (opponentBelief hN x i t) (r x) lam)) := by
      have he := gameMatrix_mulVec_reindex g i
        (beliefMixture (opponentBelief hN x i t) (r x) lam)
      have hcoords : reindex (Fintype.equivFin (OpponentProfile A i))
          (beliefMixture (opponentBelief hN x i t) (r x) lam) =
          mixture (input x).1.val (R (input x)).val lam := by
        ext c
        change (opponentBelief hN x i t ((Fintype.equivFin (OpponentProfile A i)).symm c) +
          lam * (R (input x)).val ((Fintype.equivFin (OpponentProfile A i))
            ((Fintype.equivFin (OpponentProfile A i)).symm c))) / (1 + lam) = _
        simp only [Equiv.apply_symm_apply]
        rfl
      rw [hcoords] at he
      exact he
    rw [heval] at h
    have herr : (fun a => interimPayoff (gameMatrix g i) (input x).1.val a + (input x).2.val a) =
        actionVector i (feedback V ν η x ⟨i, t⟩) :=
      interimPayoff_add_errorVector hN g V ν η x i t
    rw [herr, actionVector_maximizers, actionVector_maximizers] at h
    exact (Fintype.equivFin (A i)).injective.image_injective h
  · intro x hx
    have hezero : (input x).2.val = 0 := by
      ext a
      change feedback V ν η x ⟨i, t⟩ ((Fintype.equivFin (A i)).symm a) -
        baseEvaluation hN g x i t ((Fintype.equivFin (A i)).symm a) = 0
      rw [hx, sub_self]
    have hRzero := hzero (input x).1 (input x).2 hezero
    change opponentVector i (R (input x)).val = _
    rw [hRzero]
    exact opponentVector_beliefVector hN x i t

/-- The base game alone supplies common constants. Every subsequent finite
noise prior and every good type then has an actual continuous correction.
No correction-map existence or good-error estimate remains as an input. -/
theorem generic_all_finite_good_type_corrections [∀ i, Nonempty (A i)]
    (g : BaseGame I A) (hg : g ∉ exceptionalGames) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ C * κ₀ ≤ 1 / 2 ∧
      ∀ (N : ℕ) (hN : 0 < N) (V : StateSpace I A → StateSpace I A) (L : NNReal),
        LipschitzWith L V →
        (∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z) →
        ∀ (ν η s : ℝ), 0 ≤ ν → 0 ≤ η → 0 < s → s + 2 * η < κ₀ →
        ∀ lam : ℝ, 2 * C * (s + 2 * η) ≤ lam →
        ∀ (i : I) (t : Types I A N), t ∈ GoodTypes.goodSet (L : ℝ) ν s →
        ∃ r : Strategy I A N → OpponentProfile A i → ℝ,
          Continuous r ∧
          (∀ x, IsProbability (r x)) ∧
          (∀ x b, opponentBelief hN x i t b = 0 → r x b = 0) ∧
          (∀ x, IsProbability (beliefMixture (opponentBelief hN x i t) (r x) lam)) ∧
          (∀ x, bestReplies (evaluateBelief g i
            (beliefMixture (opponentBelief hN x i t) (r x) lam)) =
            bestReplies (feedback V ν η x ⟨i, t⟩)) ∧
          (∀ x, feedback V ν η x ⟨i, t⟩ = baseEvaluation hN g x i t →
            r x = opponentBelief hN x i t) := by
  obtain ⟨κ₀, C, hκ₀, hC, hbudget, hcorrection⟩ := generic_uniform_constants g hg
  refine ⟨κ₀, C, hκ₀, hC, hbudget, ?_⟩
  intro N hN V L hV heq ν η s hν hη hs hsmall lam hlam i t ht
  have hκ : 0 < s + 2 * η := by linarith
  have hlamnonneg : 0 ≤ lam := (by positivity : 0 ≤ 2 * C * (s + 2 * η)).trans hlam
  exact actual_good_type_correction hN g V hV heq ν η s hν hη hs i t ht lam hlamnonneg
    (hcorrection i (s + 2 * η) hκ hsmall lam hlam)

/-- From a generic base game alone, choose the actual smooth payoff extension,
its positive Lipschitz constant, and the common correction constants before
any date number or type space. No extension or correction-existence input remains. -/
theorem generic_fixed_extension_good_type_corrections [∀ i, Nonempty (A i)]
    (g : BaseGame I A) (hg : g ∉ exceptionalGames) :
    ∃ (κ₀ C : ℝ) (V : StateSpace I A → StateSpace I A) (L : NNReal),
      0 < κ₀ ∧ 0 < C ∧ C * κ₀ ≤ 1 / 2 ∧
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ 0 < L ∧ LipschitzWith L V ∧
      (∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z) ∧
      ∀ (N : ℕ) (hN : 0 < N) (ν η s : ℝ),
        0 ≤ ν → 0 ≤ η → 0 < s → s + 2 * η < κ₀ →
        ∀ lam : ℝ, 2 * C * (s + 2 * η) ≤ lam →
        ∀ (i : I) (t : Types I A N), t ∈ GoodTypes.goodSet (L : ℝ) ν s →
        ∃ r : Strategy I A N → OpponentProfile A i → ℝ,
          Continuous r ∧
          (∀ x, IsProbability (r x)) ∧
          (∀ x b, opponentBelief hN x i t b = 0 → r x b = 0) ∧
          (∀ x, IsProbability (beliefMixture (opponentBelief hN x i t) (r x) lam)) ∧
          (∀ x, bestReplies (evaluateBelief g i
            (beliefMixture (opponentBelief hN x i t) (r x) lam)) =
            bestReplies (feedback V ν η x ⟨i, t⟩)) ∧
          (∀ x, feedback V ν η x ⟨i, t⟩ = baseEvaluation hN g x i t →
            r x = opponentBelief hN x i t) := by
  obtain ⟨κ₀, C, hκ₀, hC, hbudget, hcorrection⟩ := generic_all_finite_good_type_corrections g hg
  obtain ⟨V, hVsmooth, hVsupport, heq, ⟨L, hL, hV⟩, _hderivatives⟩ :=
    Analysis.exists_payoff_extension g
  refine ⟨κ₀, C, V, L, hκ₀, hC, hbudget, hVsmooth, hVsupport, hL, hV, heq, ?_⟩
  intro N hN ν η s hν hη hs hsmall lam hlam i t ht
  exact hcorrection N hN V L hV heq ν η s hν hη hs hsmall lam hlam i t ht

end KM.GoodTypeCorrection
