import KM.TimeAgentPayoff
import KM.BeliefCorrection

/-!
# Actual joint opponent beliefs in finite matrix coordinates

Source: `260908main5.tex`, lines 894–920 and 1440–1459.
Finite relabelling preserves the full correlated belief. This module supplies
the continuous simplex/error-ball inputs to belief correction; it does not
construct the actuator or a game realization.
-/

set_option maxHeartbeats 800000
noncomputable section

namespace KM.BeliefCoordinates
open scoped BigOperators
open TimeAgentFeedback TimeAgentPayoff Regularization

section Relabel
variable {B C : Type*} [Fintype B] [Fintype C]

/-- Move coordinates along an equivalence, without changing any mass. -/
def reindex (e : B ≃ C) (p : B → ℝ) : C → ℝ := fun c => p (e.symm c)

@[simp] theorem reindex_apply (e : B ≃ C) (p : B → ℝ) (b : B) :
    reindex e p (e b) = p b := by simp [reindex]

@[simp] theorem reindex_symm (e : B ≃ C) (p : B → ℝ) :
    reindex e.symm (reindex e p) = p := by ext b; simp [reindex]

theorem reindex_sum (e : B ≃ C) (p : B → ℝ) :
    ∑ c, reindex e p c = ∑ b, p b := e.symm.sum_comp p

theorem reindex_probability (e : B ≃ C) {p : B → ℝ} (hp : IsProbability p) :
    IsProbability (reindex e p) :=
  ⟨fun c => hp.1 (e.symm c), (reindex_sum e p).trans hp.2⟩

theorem reindex_probability_iff (e : B ≃ C) (p : B → ℝ) :
    IsProbability (reindex e p) ↔ IsProbability p := by
  constructor
  · intro h
    simpa using reindex_probability e.symm h
  · exact reindex_probability e

theorem reindex_continuous (e : B ≃ C) : Continuous (reindex e) :=
  continuous_pi (fun c => continuous_apply (e.symm c))

theorem reindex_support (e : B ≃ C) (p : B → ℝ) :
    Function.support (reindex e p) = e '' Function.support p := by
  rw [e.image_eq_preimage]
  rfl

theorem reindex_positive_iff (e : B ≃ C) (p : B → ℝ) (c : C) :
    0 < reindex e p c ↔ 0 < p (e.symm c) := Iff.rfl

theorem reindex_tv (e : B ≃ C) (p q : B → ℝ) :
    tv (reindex e p) (reindex e q) = tv p q := by
  unfold tv reindex
  rw [e.symm.sum_comp (fun b => |p b-q b|)]

theorem reindex_norm (e : B ≃ C) (p : B → ℝ) : ‖reindex e p‖ = ‖p‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr
    intro c
    exact norm_le_pi_norm p (e.symm c)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (reindex e p))).mpr
    intro b
    simpa only [reindex_apply] using norm_le_pi_norm (reindex e p) (e b)

theorem reindex_supportMax_iff (e : B ≃ C) (p v : B → ℝ) :
    supportMax (reindex e p) (reindex e v) ↔ supportMax p v := by
  constructor
  · intro h a ha b
    simpa only [reindex_apply] using h (e a) (by simpa using ha) (e b)
  · intro h a ha b
    exact h (e.symm a) ha (e.symm b)
end Relabel

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance beliefCoordinatesDecidableEq : DecidableEq I := Classical.decEq I
local instance beliefCoordinatesCoordinateDecidableEq : DecidableEq (Coordinate I A) := Classical.decEq _
local instance beliefCoordinatesPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Continuity of each full joint opponent-profile coordinate, under the
fixed actual prior. The denominator is independent of the strategy. -/
theorem opponentBelief_coordinate_continuous {N : ℕ} (hN : 0 < N)
    (i : I) (t : Types I A N) (b : OpponentProfile A i) :
    Continuous (fun x : Strategy I A N => opponentBelief hN x i t b) := by
  unfold opponentBelief
  apply Continuous.div_const
  apply continuous_finset_sum
  intro u _
  by_cases hu : u i = t
  · simp only [if_pos hu]
    apply continuous_const.mul
    apply continuous_finset_prod
    intro j _
    exact strategy_coordinate_continuous (I := I) (A := A) ⟨j.val, u j⟩ (b j)
  · simp only [if_neg hu]
    exact continuous_const

theorem opponentBelief_continuous {N : ℕ} (hN : 0 < N) (i : I) (t : Types I A N) :
    Continuous (fun x : Strategy I A N => opponentBelief hN x i t) :=
  continuous_pi (opponentBelief_coordinate_continuous hN i t)

/-- Relabelling of own actions, using precisely the enumeration in gameMatrix. -/
def actionVector (i : I) (v : A i → ℝ) : Fin (Fintype.card (A i)) → ℝ :=
  reindex (Fintype.equivFin (A i)) v

/-- All opponent profiles are columns, including correlated distributions. -/
def beliefVector {N : ℕ} (hN : 0 < N) (x : Strategy I A N) (i : I)
    (t : Types I A N) : Fin (Fintype.card (OpponentProfile A i)) → ℝ :=
  reindex (Fintype.equivFin (OpponentProfile A i)) (opponentBelief hN x i t)

/-- Move a correction output back to the original joint opponent profiles. -/
def opponentVector (i : I) (r : Fin (Fintype.card (OpponentProfile A i)) → ℝ) :
    OpponentProfile A i → ℝ := reindex (Fintype.equivFin (OpponentProfile A i)).symm r

theorem opponentVector_probability (i : I) {r : Fin (Fintype.card (OpponentProfile A i)) → ℝ}
    (hr : Geometry.IsSimplexPoint r) : IsProbability (opponentVector i r) :=
  reindex_probability _ hr

theorem opponentVector_continuous (i : I) : Continuous (opponentVector (A := A) i) :=
  reindex_continuous _

theorem opponentVector_beliefVector {N : ℕ} (hN : 0 < N) (x : Strategy I A N)
    (i : I) (t : Types I A N) :
    opponentVector i (beliefVector hN x i t) = opponentBelief hN x i t :=
  reindex_symm _ _

theorem opponentVector_preserves_zeros {N : ℕ} (hN : 0 < N) (x : Strategy I A N)
    (i : I) (t : Types I A N) (r : Fin (Fintype.card (OpponentProfile A i)) → ℝ)
    (hr : ∀ c, beliefVector hN x i t c = 0 → r c = 0) :
    ∀ b, opponentBelief hN x i t b = 0 → opponentVector i r b = 0 := by
  intro b hb
  apply hr ((Fintype.equivFin (OpponentProfile A i)) b)
  simpa only [beliefVector, reindex_apply] using hb

theorem actionVector_maximizers (i : I) (v : A i → ℝ) :
    Geometry.maximizers (actionVector i v) =
      (Fintype.equivFin (A i)) '' {a | ∀ b, v b ≤ v a} := by
  rw [(Fintype.equivFin (A i)).image_eq_preimage]
  ext c
  change (∀ b, v ((Fintype.equivFin (A i)).symm b) ≤ v ((Fintype.equivFin (A i)).symm c)) ↔
    (∀ b, v b ≤ v ((Fintype.equivFin (A i)).symm c))
  constructor
  · intro h b
    simpa using h ((Fintype.equivFin (A i)) b)
  · intro h b
    exact h _

theorem beliefVector_probability {N : ℕ} (hN : 0 < N) (x : Strategy I A N)
    (i : I) (t : Types I A N) : Geometry.IsSimplexPoint (beliefVector hN x i t) :=
  reindex_probability _ (opponentBelief_probability hN x i t)

theorem beliefVector_continuous {N : ℕ} (hN : 0 < N) (i : I) (t : Types I A N) :
    Continuous (fun x : Strategy I A N => beliefVector hN x i t) :=
  (reindex_continuous _).comp (opponentBelief_continuous hN i t)

theorem beliefVector_support {N : ℕ} (hN : 0 < N) (x : Strategy I A N)
    (i : I) (t : Types I A N) :
    Function.support (beliefVector hN x i t) =
      (Fintype.equivFin (OpponentProfile A i)) '' Function.support (opponentBelief hN x i t) :=
  reindex_support _ _

/-- The actual continuous simplex-valued input expected by correction maps. -/
def beliefPoint {N : ℕ} (hN : 0 < N) (x : Strategy I A N) (i : I)
    (t : Types I A N) : Geometry.simplex (Fintype.card (OpponentProfile A i)) :=
  ⟨beliefVector hN x i t, beliefVector_probability hN x i t⟩

theorem beliefPoint_continuous {N : ℕ} (hN : 0 < N) (i : I) (t : Types I A N) :
    Continuous (fun x : Strategy I A N => beliefPoint hN x i t) :=
  (beliefVector_continuous hN i t).subtype_mk _

/-- Matrix multiplication uses exactly the same joint belief and payoff table. -/
theorem gameMatrix_mulVec_reindex (g : BaseGame I A) (i : I)
    (q : OpponentProfile A i → ℝ) :
    Matrix.mulVec (gameMatrix g i) (reindex (Fintype.equivFin (OpponentProfile A i)) q) =
      actionVector i (fun a => ∑ b : OpponentProfile A i, g i (combineAction i a b) * q b) := by
  funext a
  change (∑ c, g i (combineAction i ((Fintype.equivFin (A i)).symm a)
      ((Fintype.equivFin (OpponentProfile A i)).symm c)) *
        q ((Fintype.equivFin (OpponentProfile A i)).symm c)) = _
  exact (Fintype.equivFin (OpponentProfile A i)).symm.sum_comp
    (fun b => g i (combineAction i ((Fintype.equivFin (A i)).symm a) b) * q b)

theorem gameMatrix_mulVec_beliefVector {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (x : Strategy I A N) (i : I) (t : Types I A N) :
    Matrix.mulVec (gameMatrix g i) (beliefVector hN x i t) =
      actionVector i (baseEvaluation hN g x i t) :=
  gameMatrix_mulVec_reindex g i (opponentBelief hN x i t)

theorem interimPayoff_beliefVector {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (x : Strategy I A N) (i : I) (t : Types I A N) :
    Geometry.interimPayoff (gameMatrix g i) (beliefVector hN x i t) =
      actionVector i (baseEvaluation hN g x i t) :=
  gameMatrix_mulVec_beliefVector hN g x i t

theorem baseEvaluation_continuous {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (i : I) (t : Types I A N) :
    Continuous (fun x : Strategy I A N => baseEvaluation hN g x i t) := by
  apply continuous_pi
  intro a
  unfold baseEvaluation
  apply continuous_finset_sum
  intro b _
  exact continuous_const.mul (opponentBelief_coordinate_continuous hN i t b)

/-- The actual feedback error in the row coordinates used by correction. -/
def errorVector {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) (ν η : ℝ) (x : Strategy I A N)
    (i : I) (t : Types I A N) : Fin (Fintype.card (A i)) → ℝ :=
  actionVector i (fun a => feedback V ν η x ⟨i, t⟩ a - baseEvaluation hN g x i t a)

theorem errorVector_continuous {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) (hV : Continuous V) (ν η : ℝ)
    (i : I) (t : Types I A N) :
    Continuous (fun x : Strategy I A N => errorVector hN g V ν η x i t) := by
  apply (reindex_continuous _).comp
  exact (((continuous_apply ⟨i, t⟩).comp (feedback_continuous V hV ν η)).sub
    (baseEvaluation_continuous hN g i t))

theorem interimPayoff_add_errorVector {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) (ν η : ℝ) (x : Strategy I A N)
    (i : I) (t : Types I A N) :
    (fun a => Geometry.interimPayoff (gameMatrix g i) (beliefVector hN x i t) a +
      errorVector hN g V ν η x i t a) = actionVector i (feedback V ν η x ⟨i, t⟩) := by
  rw [interimPayoff_beliefVector]
  funext a
  dsimp [errorVector, actionVector, reindex]
  ring

/-- The good-type estimate is preserved exactly by the row enumeration. -/
theorem errorVector_good_bound {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) {L : NNReal} (hV : LipschitzWith L V)
    (heq : ∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z)
    (ν η s : ℝ) (hν : 0 ≤ ν) (hη : 0 ≤ η) (hs : 0 < s)
    (i : I) (t : Types I A N) (ht : t ∈ GoodTypes.goodSet (L : ℝ) ν s)
    (x : Strategy I A N) : ∀ a, |errorVector hN g V ν η x i t a| ≤ s + 2 * η := by
  have h := actual_feedback_sub_Gq_good_bound hN g V hV heq ν η s hν hη hs ⟨i, t⟩ ht x
  intro a
  have hb := norm_le_pi_norm
    (fun b => feedback V ν η x ⟨i, t⟩ b-baseEvaluation hN g x i t b)
    ((Fintype.equivFin (A i)).symm a)
  exact (by simpa only [Real.norm_eq_abs] using hb.trans h)

/-- Actual good-type data form the complete input of Direct Belief Correction.
Membership in the error ball follows from the proved payoff/noise estimate. -/
def goodCorrectionInput {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) {L : NNReal} (hV : LipschitzWith L V)
    (heq : ∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z)
    (ν η s : ℝ) (hν : 0 ≤ ν) (hη : 0 ≤ η) (hs : 0 < s)
    (i : I) (t : Types I A N) (ht : t ∈ GoodTypes.goodSet (L : ℝ) ν s)
    (x : Strategy I A N) :
    Geometry.simplex (Fintype.card (OpponentProfile A i)) ×
      Geometry.errorBall (Fintype.card (A i)) (s + 2 * η) :=
  (beliefPoint hN x i t,
    ⟨errorVector hN g V ν η x i t, errorVector_good_bound hN g V hV heq ν η s hν hη hs i t ht x⟩)

theorem goodCorrectionInput_continuous {N : ℕ} (hN : 0 < N) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) {L : NNReal} (hV : LipschitzWith L V)
    (heq : ∀ z, Analysis.BlockSimplexes z → V z = Analysis.payoffPolynomial g z)
    (ν η s : ℝ) (hν : 0 ≤ ν) (hη : 0 ≤ η) (hs : 0 < s)
    (i : I) (t : Types I A N) (ht : t ∈ GoodTypes.goodSet (L : ℝ) ν s) :
    Continuous (goodCorrectionInput hN g V hV heq ν η s hν hη hs i t ht) :=
  (beliefPoint_continuous hN i t).prodMk
    ((errorVector_continuous hN g V hV.continuous ν η i t).subtype_mk _)

end KM.BeliefCoordinates
