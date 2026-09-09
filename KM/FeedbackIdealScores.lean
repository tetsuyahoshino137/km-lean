import KM.GoodTypeCorrection
import KM.BadTypeTargets

/-! Source 1440–1483: the ideal unnormalized numerator for the actual finite
time-agent problem. This module constructs ideal vectors, not an elaboration.
The positive original marginal and the factor 1+λ preserve every payoff tie. -/

set_option maxHeartbeats 800000
noncomputable section
namespace KM.FeedbackIdealScores

open TimeAgentFeedback TimeAgentPayoff GoodTypeCorrection BeliefCoordinates
open scoped BigOperators ContDiff

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance feedbackIdealScoresDecidableEq : DecidableEq I := Classical.decEq I
local instance feedbackIdealScoresCoordinateDecidableEq : DecidableEq (Coordinate I A) :=
  Classical.decEq _
local instance feedbackIdealScoresPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

theorem evaluateBelief_mixture (g : BaseGame I A) (i : I)
    (q r : OpponentProfile A i → ℝ) (lam : ℝ) (a : A i) :
    evaluateBelief g i (beliefMixture q r lam) a =
      (evaluateBelief g i q a + lam * evaluateBelief g i r a) / (1 + lam) := by
  simp only [evaluateBelief, beliefMixture, ← mul_div_assoc, mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem evaluateBelief_continuous {X : Type*} [TopologicalSpace X]
    (g : BaseGame I A) (i : I) (r : X → OpponentProfile A i → ℝ)
    (hr : Continuous r) (a : A i) : Continuous (fun x => evaluateBelief g i (r x) a) := by
  apply continuous_finset_sum
  intro b _
  exact continuous_const.mul ((continuous_apply b).comp hr)

/-- All coordinates use the same fixed good set and the same fixed λ.
The full joint opponent belief is the actual common-prior conditional belief. -/
def idealScores {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) (ν η : ℝ)
    (S : Set (Types I A N)) (lam : ℝ)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (a₀ : ∀ i, A i) (x : Strategy I A N) (c : Agent I A N) (a : A c.1) : ℝ :=
  typeMarginal I (commonPrior N hN) c.1 c.2 *
    if c.2 ∈ S then
      evaluateBelief g c.1 (opponentBelief hN x c.1 c.2) a +
        lam * evaluateBelief g c.1 (r c x) a
    else feedback V ν η x c a - feedback V ν η x c (a₀ c.1)

theorem idealScores_good_normalization {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) (ν η : ℝ)
    (S : Set (Types I A N)) (lam : ℝ) (hlam : 0 ≤ lam)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (a₀ : ∀ i, A i) (x : Strategy I A N) (c : Agent I A N) (hc : c.2 ∈ S)
    (a : A c.1) :
    idealScores hN g V ν η S lam r a₀ x c a =
      (typeMarginal I (commonPrior N hN) c.1 c.2 * (1+lam)) *
        evaluateBelief g c.1
          (beliefMixture (opponentBelief hN x c.1 c.2) (r c x) lam) a := by
  rw [idealScores, if_pos hc, evaluateBelief_mixture]
  have hn : 1+lam ≠ 0 := ne_of_gt (by linarith)
  field_simp

/-- At a bad type the prescribed scalar binary target realizes the ideal
numerator. The actual construction of its output states is not asserted here. -/
theorem idealScores_bad_encoding {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) (ν η : ℝ)
    (S : Set (Types I A N)) (lam : ℝ)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (a₀ : ∀ i, A i) (x : Strategy I A N) (c : Agent I A N) (hc : c.2 ∉ S)
    (M : ℝ) (q : A c.1 → ℝ)
    (hq : ∀ a, 2*M*(q a-1/2) = feedback V ν η x c a-feedback V ν η x c (a₀ c.1))
    (a : A c.1) :
    idealScores hN g V ν η S lam r a₀ x c a =
      typeMarginal I (commonPrior N hN) c.1 c.2 * (2*M*(q a-1/2)) := by
  simp only [idealScores, if_neg hc, hq]

theorem idealScores_continuous {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) (hV : Continuous V) (ν η : ℝ)
    (S : Set (Types I A N)) (lam : ℝ)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (hr : ∀ c, Continuous (r c)) (a₀ : ∀ i, A i) (c : Agent I A N) (a : A c.1) :
    Continuous (fun x => idealScores hN g V ν η S lam r a₀ x c a) := by
  have hw (b : A c.1) : Continuous (fun x : Strategy I A N => feedback V ν η x c b) :=
    (continuous_apply b).comp ((continuous_apply c).comp (feedback_continuous V hV ν η))
  unfold idealScores
  apply continuous_const.mul
  by_cases hc : c.2 ∈ S
  · simp only [if_pos hc]
    exact (evaluateBelief_continuous g c.1 _ (opponentBelief_continuous hN c.1 c.2) a).add
      (continuous_const.mul (evaluateBelief_continuous g c.1 _ (hr c) a))
  · simp only [if_neg hc]
    exact (hw a).sub (hw (a₀ c.1))

/-- This is an explicit conditional algebraic lemma: its correction hypothesis
is discharged by generic_fixed_extension_ideal_scores below. -/
theorem idealScores_max_iff {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) (ν η : ℝ)
    (S : Set (Types I A N)) (lam : ℝ) (hlam : 0 ≤ lam)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (hmax : ∀ c, c.2 ∈ S → ∀ x,
      bestReplies (evaluateBelief g c.1
        (beliefMixture (opponentBelief hN x c.1 c.2) (r c x) lam)) =
        bestReplies (feedback V ν η x c))
    (a₀ : ∀ i, A i) (x : Strategy I A N) (c : Agent I A N) (a : A c.1) :
    (∀ b, idealScores hN g V ν η S lam r a₀ x c b ≤
      idealScores hN g V ν η S lam r a₀ x c a) ↔
      (∀ b, feedback V ν η x c b ≤ feedback V ν η x c a) := by
  have hp := commonPrior_positive_marginal (I := I) (A := A) hN c.1 c.2
  by_cases hc : c.2 ∈ S
  · simp_rw [idealScores_good_normalization hN g V ν η S lam hlam r a₀ x c hc]
    have hscale : 0 < typeMarginal I (commonPrior N hN) c.1 c.2 * (1+lam) := by positivity
    simp_rw [mul_le_mul_iff_right₀ hscale]
    exact Set.ext_iff.mp (hmax c hc x) a
  · simp only [idealScores, if_neg hc, mul_le_mul_iff_right₀ hp, sub_le_sub_iff_right]

/-- Simultaneous choice of corrections on the actual finite type space.
At unused bad types r is simply the original belief. No extra correction
existence assumption is placed in the final generic theorem. -/
theorem choose_corrections {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) (ν η : ℝ)
    (S : Set (Types I A N)) (lam : ℝ)
    (hex : ∀ (i : I) (t : Types I A N), t ∈ S →
      ∃ r : Strategy I A N → OpponentProfile A i → ℝ,
        Continuous r ∧ (∀ x, IsProbability (r x)) ∧
        (∀ x b, opponentBelief hN x i t b = 0 → r x b = 0) ∧
        (∀ x, bestReplies (evaluateBelief g i
          (beliefMixture (opponentBelief hN x i t) (r x) lam)) =
            bestReplies (feedback V ν η x ⟨i,t⟩))) :
    ∃ r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ,
      (∀ c, Continuous (r c)) ∧ (∀ c x, IsProbability (r c x)) ∧
      (∀ c x b, opponentBelief hN x c.1 c.2 b = 0 → r c x b = 0) ∧
      (∀ c, c.2 ∈ S → ∀ x, bestReplies (evaluateBelief g c.1
        (beliefMixture (opponentBelief hN x c.1 c.2) (r c x) lam)) =
          bestReplies (feedback V ν η x c)) := by
  have hall (c : Agent I A N) :
      ∃ r : Strategy I A N → OpponentProfile A c.1 → ℝ,
        Continuous r ∧ (∀ x, IsProbability (r x)) ∧
        (∀ x b, opponentBelief hN x c.1 c.2 b = 0 → r x b = 0) ∧
        (c.2 ∈ S → ∀ x, bestReplies (evaluateBelief g c.1
          (beliefMixture (opponentBelief hN x c.1 c.2) (r x) lam)) =
            bestReplies (feedback V ν η x c)) := by
    by_cases hc : c.2 ∈ S
    · obtain ⟨r,hr,hp,hs,hm⟩ := hex c.1 c.2 hc
      exact ⟨r,hr,hp,hs,fun _ => hm⟩
    · refine ⟨fun x => opponentBelief hN x c.1 c.2,
        opponentBelief_continuous hN c.1 c.2,
        fun x => opponentBelief_probability hN x c.1 c.2, ?_, ?_⟩
      · intro x b hb; exact hb
      · exact fun h => (hc h).elim
  choose r hr hp hs hm using hall
  exact ⟨r,hr,hp,hs,hm⟩

/-- For each actual type, choose the finite binary payoff scale from the fixed
continuous feedback map. This is before any actuator accuracy is chosen.
The targets are provided even at good types, where no such output is used. -/
theorem actual_bad_type_targets {N : ℕ} [∀ i, Nonempty (A i)]
    (V : StateSpace I A → StateSpace I A) (hV : Continuous V) (ν η : ℝ)
    (a₀ : ∀ i, A i) :
    ∃ (M : Agent I A N → ℝ)
      (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ),
      (∀ c, 0 < M c) ∧
      (∀ c x a, 1+|feedback V ν η x c a-feedback V ν η x c (a₀ c.1)| < M c) ∧
      (∀ c a, Continuous (fun x => q c x a)) ∧
      (∀ c x a, 0 < q c x a ∧ q c x a < 1) ∧
      (∀ c x a, 2*M c*(q c x a-1/2) =
        feedback V ν η x c a-feedback V ν η x c (a₀ c.1)) := by
  have hex (c : Agent I A N) := exists_bad_type_targets
    (fun x : Strategy I A N => feedback V ν η x c)
    (fun a => (continuous_apply a).comp
      ((continuous_apply c).comp (feedback_continuous V hV ν η))) (a₀ c.1)
  choose M q hM hb hqcont hqprob hqeq using hex
  exact ⟨M,q,hM,hb,hqcont,hqprob,hqeq⟩

/-- Closed construction of the actual ideal score vectors, with no correction,
maximizer-equivalence, or continuity hypothesis left as an input.
The common mass is λ=2C(s+2η). The finite problem is fixed before choosing
the per-type bad-output scale M, and no actuator precision occurs here. -/
theorem generic_fixed_extension_ideal_scores [∀ i, Nonempty (A i)]
    (g : BaseGame I A) (hg : g ∉ exceptionalGames) (a₀ : ∀ i, A i) :
    ∃ (κ₀ C : ℝ) (V : StateSpace I A → StateSpace I A) (L : NNReal),
      0 < κ₀ ∧ 0 < C ∧ C * κ₀ ≤ 1/2 ∧
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ 0 < L ∧ LipschitzWith L V ∧
      (∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z) ∧
      ∀ (N : ℕ) (hN : 0 < N) (ν η s : ℝ),
        0 ≤ ν → 0 ≤ η → 0 < s → s+2*η < κ₀ →
        let lam := 2*C*(s+2*η)
        let S := GoodTypes.goodSet (L : ℝ) ν s
        0 < lam ∧ lam ≤ 1 ∧
        ∃ (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
          (M : Agent I A N → ℝ)
          (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ),
          (∀ c, Continuous (r c)) ∧
          (∀ c x, IsProbability (r c x)) ∧
          (∀ c x b, opponentBelief hN x c.1 c.2 b = 0 → r c x b = 0) ∧
          (∀ c x, IsProbability
            (beliefMixture (opponentBelief hN x c.1 c.2) (r c x) lam)) ∧
          (∀ c, c.2 ∈ S → ∀ x, bestReplies (evaluateBelief g c.1
            (beliefMixture (opponentBelief hN x c.1 c.2) (r c x) lam)) =
              bestReplies (feedback V ν η x c)) ∧
          (∀ c a, Continuous (fun x => idealScores hN g V ν η S lam r a₀ x c a)) ∧
          (∀ x c a,
            (∀ b, idealScores hN g V ν η S lam r a₀ x c b ≤
              idealScores hN g V ν η S lam r a₀ x c a) ↔
                (∀ b, feedback V ν η x c b ≤ feedback V ν η x c a)) ∧
          (∀ c, 0 < M c) ∧
          (∀ c x a, 1+|feedback V ν η x c a-feedback V ν η x c (a₀ c.1)| < M c) ∧
          (∀ c a, Continuous (fun x => q c x a)) ∧
          (∀ c x a, 0 < q c x a ∧ q c x a < 1) ∧
          (∀ c x a, 2*M c*(q c x a-1/2) =
            feedback V ν η x c a-feedback V ν η x c (a₀ c.1)) := by
  obtain ⟨κ₀,C,V,L,hκ₀,hC,hbudget,hVsmooth,hVsupport,hL,hV,heq,hcorr⟩ :=
    generic_fixed_extension_good_type_corrections g hg
  refine ⟨κ₀,C,V,L,hκ₀,hC,hbudget,hVsmooth,hVsupport,hL,hV,heq,?_⟩
  intro N hN ν η s hν hη hs hsmall
  dsimp only
  have hκ : 0 < s+2*η := by linarith
  obtain ⟨hlam,hlarge⟩ := canonical_mass_bounds hC hκ hsmall hbudget
  refine ⟨hlam,hlarge,?_⟩
  obtain ⟨r,hr,hp,hsupp,hm⟩ := choose_corrections hN g V ν η
    (GoodTypes.goodSet (L : ℝ) ν s) (2*C*(s+2*η)) (by
      intro i t ht
      obtain ⟨r,hr,hp,hsupp,_hmix,hm,_hzero⟩ :=
        hcorr N hN ν η s hν hη hs hsmall (2*C*(s+2*η)) le_rfl i t ht
      exact ⟨r,hr,hp,hsupp,hm⟩)
  obtain ⟨M,q,hM,hb,hqcont,hqprob,hqeq⟩ := actual_bad_type_targets V hV.continuous ν η a₀
  refine ⟨r,M,q,hr,hp,hsupp,?_,hm,?_,?_,hM,hb,hqcont,hqprob,hqeq⟩
  · intro c x
    exact beliefMixture_probability (opponentBelief_probability hN x c.1 c.2)
      (hp c x) hlam.le
  · intro c a
    exact idealScores_continuous hN g V hV.continuous ν η _ _ r hr a₀ c a
  · intro x c a
    exact idealScores_max_iff hN g V ν η _ _ hlam.le r hm a₀ x c a

#print axioms idealScores_good_normalization
#print axioms idealScores_max_iff
#print axioms actual_bad_type_targets
#print axioms generic_fixed_extension_ideal_scores

end KM.FeedbackIdealScores
