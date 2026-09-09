import KM.ManyGateRealization

/-! Concrete interfaces for original labels and every reachable filler type. -/
noncomputable section
namespace KM.ManyGateNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance manyInterfaceIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance manyInterfacePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

@[simp] theorem observation_original (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
    (R C : I) (recipient : O R) {M : ℕ} (last : Fin M) (t : ∀ i, O i) (i : I) :
    observation R C recipient last (.inl t) i = originalType p hO R C recipient last i (t i) :=
  Subtype.ext rfl

theorem read_fills_unused (R C : I) (recipient : O R) {M : ℕ}
    (last n : Fin M) (s : Source O R) (i : I) (hiR : i ≠ R) (his : i ≠ s.1) :
    rawObserve R C recipient last (.inr (readExtra n s)) i = .inr (.inr (readExtra n s)) := by
  simp [rawObserve, extraObserve, readExtra, hiR, his]

theorem pair_fills_unused (R C : I) (recipient : O R) {M : ℕ}
    (last n j : Fin M) (i : I) (hiR : i ≠ R) (hiC : i ≠ C) :
    rawObserve R C recipient last (.inr (pairExtra n j)) i = .inr (.inr (pairExtra n j)) := by
  simp [rawObserve, extraObserve, pairExtra, hiR, hiC]

theorem output_fills_unused (R C : I) (recipient : O R) {M : ℕ}
    (last : Fin M) (i : I) (hiR : i ≠ R) (hiC : i ≠ C) :
    rawObserve R C recipient last (.inr outputExtra) i = .inr (.inr outputExtra) := by
  simp [rawObserve, extraObserve, outputExtra, hiR, hiC]

/-- Every actual type bearing a filler label occurs at that label's state.
There are no unreachable filler labels and no filler shared between states. -/
theorem reachable_filler_at_own_state (R C : I) (recipient : O R) {M : ℕ}
    (last : Fin M) (i : I) (ti : Types R C recipient last i) (s : Extra O R M)
    (ht : ti.val = .inr (.inr s)) :
    rawObserve R C recipient last (.inr s) i = .inr (.inr s) := by
  obtain ⟨ω, hω⟩ := ti.property
  have he := hω.trans ht
  have htag := filler_tag_unique R C recipient last ω i s he
  simpa only [htag] using he

/-- Positive marginals in the usual probability definition are exactly the
finite supported-occurrence hypothesis used by the construction. -/
theorem positiveOriginalMarginals_iff (p : DiscreteProb (∀ i, O i)) :
    PositiveOriginalMarginals p ↔ ∀ i t, 0 < typeMarginal I p i t := by
  classical
  constructor
  · intro h i t
    obtain ⟨v, hv, hp⟩ := h i t
    exact NoisePrior.eventMass_pos_of_point p _ hv hp
  · intro h i t
    have ht := h i t
    unfold typeMarginal DiscreteProb.eventMass at ht
    rw [tsum_fintype, Finset.sum_pos_iff_of_nonneg] at ht
    · obtain ⟨v, _, hv⟩ := ht
      split_ifs at hv with he
      · exact ⟨v, he, hv⟩
      · exact (lt_irrefl _ hv).elim
    · intro v _
      split_ifs
      · exact p.nonneg v
      · exact le_rfl

variable (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : Specification O A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

include hRC in
theorem every_bne_every_filler_committed
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (hσ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).IsBNE σ)
    (i : I) (ti : Types R C recipient last i) (s : Extra O R M)
    (ht : ti.val = .inr (.inr s)) : σ i ti (fillerAction i) = 1 := by
  have hf := reachable_filler_at_own_state R C recipient last i ti s ht
  have he : ti = fillerType R C recipient last s i hf := Subtype.ext ht
  rw [he]
  exact every_bne_filler_committed p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow
    fillerAction r varpi hr hv σ hσ s i hf

#print axioms every_bne_every_filler_committed
#print axioms exists_small_network
end KM.ManyGateNetwork
