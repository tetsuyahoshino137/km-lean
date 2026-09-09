import KM.ManyGateConstruction

/-! Atomwise gate expectations integrate out every unused opponent's arbitrary
mixed action. In particular no filler commitment is assumed in these identities. -/
noncomputable section
namespace KM.ManyGateNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance manyExpectationIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance manyExpectationPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : Specification O A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

def atomExpectation (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (i : I) (a : A i) (ω : Atom O R M) : ℝ :=
  ∑ v : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).OpponentAction i,
    (∏ j : {j : I // j ≠ i}, σ j (observation R C recipient last ω j) (v j)) *
      atomPayoff R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r i
        ((game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).insertAction i a v) ω

private theorem opponent_constant
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (i : I) (ω : Atom O R M) (z : ℝ) :
    (∑ v : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).OpponentAction i,
      (∏ j : {j : I // j ≠ i}, σ j (observation R C recipient last ω j) (v j)) * z) = z := by
  rw [← Finset.sum_mul]
  have ht := (independentAction {j : I // j ≠ i} (fun j => A j)
    (fun j => σ j (observation R C recipient last ω j))).finite_total
  change (∑ v : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).OpponentAction i,
    ∏ j : {j : I // j ≠ i}, σ j (observation R C recipient last ω j) (v j)) = 1 at ht
  rw [ht, one_mul]

theorem expectation_read
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (n : Fin M) (s : Source O R) (a : A R) :
    atomExpectation p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
      σ R a (.inr (readExtra n s)) =
      if a = Rhigh then (∑ b, N.input n s b * σ s.1 (originalType p hO R C recipient last s.1 s.2) b)/r
      else if a = Rlow then 0 else -1 := by
  classical
  unfold atomExpectation
  simp only [atomPayoff, rawObserve, extraObserve, readExtra, ↓reduceDIte, ↓reduceIte, controllerPayoff]
  by_cases hh : a = Rhigh
  · subst a
    simp only [Elaboration.insertAction, GateExtension.helperPayoff, ↓reduceDIte, s.1.property, ↓reduceIte]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    have h := independentAction_expectation_coordinate
      (fun k : {k : I // k ≠ R} => σ k (observation R C recipient last (.inr (readExtra n s)) k))
      s.1 (N.input n s)
    rw [observation_read_source p hO R C recipient last n s] at h
    simpa only [mul_comm, readExtra] using h
  · by_cases hl : a = Rlow
    · subst a
      simp [Elaboration.insertAction, GateExtension.helperPayoff, hh]
    · simp only [Elaboration.insertAction, GateExtension.helperPayoff, hh, hl, ↓reduceDIte, ↓reduceIte]
      exact opponent_constant p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
        σ R (.inr (readExtra n s)) (-1)

theorem expectation_controller_pair
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (n j : Fin M) (a : A R) :
    atomExpectation p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
      σ R a (.inr (pairExtra n j)) =
      if a = Rhigh then
        (if n = j then N.bias n - σ C (outputType R C hRC recipient last j) Chigh
          else N.wire n j * σ C (outputType R C hRC recipient last j) Chigh)/r
      else if a = Rlow then 0 else -1 := by
  classical
  unfold atomExpectation
  simp only [atomPayoff, rawObserve, extraObserve, pairExtra, ↓reduceIte, controllerPayoff]
  by_cases hh : a = Rhigh
  · subst a
    simp only [Elaboration.insertAction, GateExtension.helperPayoff, ↓reduceDIte, Ne.symm hRC, ↓reduceIte]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    by_cases hnj : n = j
    · subst j
      simp only [↓reduceIte]
      have h := independentAction_expectation_affine_indicator
        (fun k : {k : I // k ≠ R} => σ k (observation R C recipient last (.inr (pairExtra n n)) k))
        ⟨C, Ne.symm hRC⟩ Chigh (-1) (N.bias n)
      rw [observation_pair_output R C hRC recipient last n n] at h
      simpa only [neg_one_mul,
        sub_eq_add_neg, add_comm, pairExtra] using h
    · simp only [if_neg hnj]
      have h := independentAction_expectation_affine_indicator
        (fun k : {k : I // k ≠ R} => σ k (observation R C recipient last (.inr (pairExtra n j)) k))
        ⟨C, Ne.symm hRC⟩ Chigh (N.wire n j) 0
      rw [observation_pair_output R C hRC recipient last n j] at h
      simpa only [add_zero, pairExtra] using h
  · by_cases hl : a = Rlow
    · subst a
      simp [Elaboration.insertAction, GateExtension.helperPayoff, hh]
    · simp only [Elaboration.insertAction, GateExtension.helperPayoff, hh, hl, ↓reduceDIte, ↓reduceIte]
      exact opponent_constant p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
        σ R (.inr (pairExtra n j)) (-1)

include hRC in
theorem expectation_output_pair
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (n j : Fin M) (a : A C) :
    atomExpectation p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
      σ C a (.inr (pairExtra n j)) =
      if n = j then
        if a = Chigh then (σ R (controllerType R C recipient last n) Rhigh-1/2)/r
        else if a = Clow then 0 else -1
      else 0 := by
  classical
  unfold atomExpectation
  simp only [atomPayoff, rawObserve, extraObserve, pairExtra, if_neg (Ne.symm hRC), ↓reduceIte,
    outputPayoff]
  by_cases hnj : n = j
  · subst j
    simp only [↓reduceIte]
    by_cases hh : a = Chigh
    · subst a
      simp only [Elaboration.insertAction, GateExtension.helperPayoff, ↓reduceDIte, hRC, ↓reduceIte]
      simp only [← mul_div_assoc, ← Finset.sum_div]
      congr 1
      have h := independentAction_expectation_affine_indicator
        (fun k : {k : I // k ≠ C} => σ k (observation R C recipient last (.inr (pairExtra n n)) k))
        ⟨R, hRC⟩ Rhigh 1 (-(1/2))
      rw [observation_pair_controller] at h
      simpa only [one_mul, ← sub_eq_add_neg, pairExtra] using h
    · by_cases hl : a = Clow
      · subst a
        simp [Elaboration.insertAction, GateExtension.helperPayoff, hh]
      · simp only [Elaboration.insertAction, GateExtension.helperPayoff, hh, hl, ↓reduceDIte, ↓reduceIte]
        exact opponent_constant p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
          σ C (.inr (pairExtra n n)) (-1)
  · simp [hnj]

include hRC in
@[simp] theorem expectation_output_passive
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (a : A C) :
    atomExpectation p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
      σ C a (.inr outputExtra) = 0 := by
  simp [atomExpectation, atomPayoff, rawObserve, extraObserve, Ne.symm hRC,
    outputPayoff, outputExtra]

end KM.ManyGateNetwork
