import KM.ManyGateNumerators

/-! Each fresh filler appears at one positive atom and is unconditionally
committed by the concrete bounded payoff table (one at its designated action,
zero elsewhere). Gate evaluation does not rely on this commitment. -/
noncomputable section
namespace KM.ManyGateNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance manyFillerIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance manyFillerPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : Specification O A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

theorem extra_prior_pos (s : Extra O R M) : 0 < atomPrior p r varpi hr hv (.inr s) := by
  rcases s with ns | (nj | u)
  · exact div_pos hr (totalWeight_pos hr hv)
  · exact div_pos hr (totalWeight_pos hr hv)
  · exact div_pos hv (totalWeight_pos hr hv)

theorem expectation_filler
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (s : Extra O R M) (i : I)
    (hf : rawObserve R C recipient last (.inr s) i = .inr (.inr s)) (a : A i) :
    atomExpectation p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
      σ i a (.inr s) = if a = fillerAction i then 1 else 0 := by
  have ht := (independentAction {j : I // j ≠ i} (fun j => A j)
    (fun j => σ j (observation R C recipient last (.inr s) j))).finite_total
  simp only [independentAction] at ht
  unfold atomExpectation
  simp only [atomPayoff, hf, Elaboration.insertAction, ↓reduceDIte]
  rw [← Finset.sum_mul, ht, one_mul]

include hRC in
theorem filler_numerator
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (s : Extra O R M) (i : I)
    (hf : rawObserve R C recipient last (.inr s) i = .inr (.inr s)) (a : A i) :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).expectedPayoffNumerator
      σ i (fillerType R C recipient last s i hf) a =
      atomPrior p r varpi hr hv (.inr s) * (if a = fillerAction i then 1 else 0) := by
  classical
  rw [numerator_atoms p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv]
  simp only [fillerType]
  rw [Finset.sum_eq_single (.inr s)]
  · rw [if_pos hf, expectation_filler p hO R C recipient last g N Rhigh Rlow Chigh Clow
      fillerAction r varpi hr hv σ s i hf a]
  · intro ω _ hω
    by_cases he : rawObserve R C recipient last ω i = .inr (.inr s)
    · exact (hω (filler_tag_unique R C recipient last ω i s he)).elim
    · exact if_neg he
  · simp

include hRC in
theorem every_bne_filler_committed
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (hσ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).IsBNE σ)
    (s : Extra O R M) (i : I)
    (hf : rawObserve R C recipient last (.inr s) i = .inr (.inr s)) :
    σ i (fillerType R C recipient last s i hf) (fillerAction i) = 1 := by
  classical
  have hz : ∀ a, a ≠ fillerAction i → σ i (fillerType R C recipient last s i hf) a = 0 := by
    intro a ha
    by_contra he
    have hp : 0 < σ i (fillerType R C recipient last s i hf) a :=
      lt_of_le_of_ne ((σ i _).nonneg a) (Ne.symm he)
    have hle := ((game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).interimPayoff_le_iff_numerator_le
      σ i (fillerType R C recipient last s i hf) (fillerAction i) a).mp
        (hσ i (fillerType R C recipient last s i hf) a hp (fillerAction i))
    rw [filler_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv,
      filler_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv] at hle
    simp only [if_neg ha, ↓reduceIte, mul_one, mul_zero] at hle
    exact (not_le_of_gt (extra_prior_pos p R r varpi hr hv s)) hle
  have ht := (σ i (fillerType R C recipient last s i hf)).finite_total
  rw [Finset.sum_eq_single (fillerAction i)] at ht
  · exact ht
  · intro a _ ha
    exact hz a ha
  · simp

#print axioms every_bne_filler_committed
end KM.ManyGateNetwork
