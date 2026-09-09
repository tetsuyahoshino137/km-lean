import KM.QuantileTypeOccurrences

/-! Atomwise expectations of flags and final scorers, uniformly in every
other player's mixed action, including every filler. -/
noncomputable section
namespace KM.QuantileExtension
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
local instance quantileExpectedIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileExpectedPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (R C : I) (recipient : E.Types R) {Θ K : ℕ} (source : Fin K → E.Types C)
  (S : (i : I) → Set (E.Types i)) (g : BaseGame I A)
  (Rhigh Rlow : A R) (Chigh : A C) (fillerAction : ∀ i, A i)
  (profiles : Fin (K+1) → (h : Opponent R) → A h.val) (r v : ℝ)
  (hr : 0 < r) (hv : 0 < v) (hΘ : 0 < Θ)

def expectation
    (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (i : I) (a : A i) (x : Extra R Θ K) : ℝ :=
  ∑ b : E.OpponentAction i, (∏ j : {j : I // j ≠ i}, σ j (observation E R C recipient source x j) (b j)) *
    helperPayoff R C Rhigh Rlow Chigh fillerAction profiles r i (E.insertAction i a b) x

theorem opponent_constant
    (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (i : I) (x : Extra R Θ K) (z : ℝ) :
    (∑ b : E.OpponentAction i, (∏ j : {j : I // j ≠ i}, σ j (observation E R C recipient source x j) (b j))*z)=z := by
  rw [← Finset.sum_mul]
  have ht := (independentAction {j : I // j ≠ i} (fun j => A j)
    (fun j => σ j (observation E R C recipient source x j))).finite_total
  simp only [independentAction] at ht
  rw [ht, one_mul]

theorem expectation_flag (hRC : R ≠ C)
    (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (m : Fin Θ) (l : Fin K) (a : A R) :
    expectation E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ R a (flagState m l) =
      if a=Rhigh then (σ C (.inl (source l)) Chigh-OutputLabels.midpoint Θ m.val)/r
      else if a=Rlow then 0 else -1 := by
  unfold expectation
  simp only [helperPayoff, flagState, ↓reduceIte]
  by_cases hh : a=Rhigh
  · subst a
    simp only [GateExtension.helperPayoff, Elaboration.insertAction, Ne.symm hRC, ↓reduceDIte, ↓reduceIte]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    have he := independentAction_expectation_affine_indicator
      (fun j : {j : I // j ≠ R} => σ j (observation E R C recipient source (flagState m l) j))
      ⟨C,Ne.symm hRC⟩ Chigh 1 (-(OutputLabels.midpoint Θ m.val))
    rw [observation_flag_C E R C recipient source hRC m l] at he
    simpa only [one_mul, ← sub_eq_add_neg, flagState] using he
  · by_cases hl : a=Rlow
    · subst a
      simp [GateExtension.helperPayoff, Elaboration.insertAction, hh]
    · simp only [GateExtension.helperPayoff, Elaboration.insertAction, hh, hl, ↓reduceDIte, ↓reduceIte]
      exact opponent_constant E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ R _ (-1)

theorem expectation_score
    (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (m : Fin Θ) (l : Fin K) (h : Opponent R) (a : A h.val) :
    expectation E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ h.val a (scoreState m l h) =
      σ R (flagType E R C recipient source m l) Rhigh *
        ((if a=profiles l.castSucc h then 1 else 0)-(if a=profiles l.succ h then 1 else 0))/r := by
  unfold expectation
  simp only [helperPayoff, scoreState, Elaboration.insertAction, Ne.symm h.property,
    ↓reduceDIte, ↓reduceIte]
  simp only [← mul_div_assoc, ← Finset.sum_div]
  congr 1
  have he := independentAction_expectation_affine_indicator
    (fun j : {j : I // j ≠ h.val} => σ j (observation E R C recipient source (scoreState m l h) j))
    ⟨R,Ne.symm h.property⟩ Rhigh
      ((if a=profiles l.castSucc h then 1 else 0)-(if a=profiles l.succ h then 1 else 0)) 0
  rw [observation_score_R] at he
  convert he using 1
  · apply Finset.sum_congr rfl
    intro b _
    simp only [add_zero, scoreState]
    ring
  · simp only [add_zero]
    ring

theorem expectation_constant
    (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (m : Fin Θ) (h : Opponent R) (a : A h.val) :
    expectation E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ h.val a (constantState m h) =
      (if a=profiles (Fin.last K) h then 1 else 0)/r := by
  unfold expectation
  simp only [helperPayoff, constantState, Elaboration.insertAction, ↓reduceDIte, ↓reduceIte]
  exact opponent_constant E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ h.val _ _

theorem expectation_flag_passive
    (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (m : Fin Θ) (l : Fin K) (h : Opponent R) (a : A R) :
    expectation E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ R a (scoreState m l h)=0 := by
  simp [expectation, helperPayoff, scoreState, Ne.symm h.property]

theorem expectation_output
    (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (m : Fin Θ) (i : I) (a : A i) :
    expectation E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ i a (outputState m)=0 := by
  simp [expectation, helperPayoff, outputState]

#print axioms expectation_flag
#print axioms expectation_score
end KM.QuantileExtension
