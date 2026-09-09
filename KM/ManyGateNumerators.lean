import KM.ManyGateExpectations

/-! Complete interim numerators for all gates of the general-player network. -/
noncomputable section
namespace KM.ManyGateNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance manyNumeratorIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance manyNumeratorPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : Specification O A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

include hRC in
theorem numerator_atoms
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (i : I) (ti : Types R C recipient last i) (a : A i) :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).expectedPayoffNumerator σ i ti a =
      ∑ ω, if rawObserve R C recipient last ω i = ti.val then atomPrior p r varpi hr hv ω *
        atomExpectation p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv σ i a ω else 0 := by
  classical
  unfold Elaboration.expectedPayoffNumerator game TrimmedFiniteStateBuilder.build
  rw [FiniteStateBuilder.build_interimNumerator _ _ _ _
    (TrimmedFiniteStateBuilder.observation_injective _ (rawObserve_injective R C hRC recipient last))]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [TrimmedFiniteStateBuilder.observation, Subtype.ext_iff, observation,
    atomExpectation]
  rfl

include hRC in
theorem controller_numerator_atoms
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (n : Fin M) (a : A R) :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).expectedPayoffNumerator
      σ R (controllerType R C recipient last n) a =
      (∑ s : Source O R, (r/totalWeight O R M r varpi)*
        atomExpectation p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
          σ R a (.inr (readExtra n s))) +
      ∑ j, (r/totalWeight O R M r varpi)*
        atomExpectation p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
          σ R a (.inr (pairExtra n j)) := by
  classical
  rw [numerator_atoms p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, rawObserve, extraObserve,
    controllerType, atomPrior_mass, rawWeight, readExtra, pairExtra]
  congr 1 <;> rw [Finset.sum_comm] <;> simp

include hRC in
theorem read_ne_output_node (n : Fin M) (s : Source O R) (j : Fin M) :
    rawObserve R C recipient last (.inr (readExtra n s)) C ≠ .inr (.inl j) := by
  simp only [rawObserve, extraObserve, readExtra, dif_neg (Ne.symm hRC)]
  split_ifs <;> simp

theorem output_numerator_atoms
    (σ : (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).Strategy)
    (j : Fin M) (a : A C) :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).expectedPayoffNumerator
      σ C (outputType R C hRC recipient last j) a =
      ∑ n, (r/totalWeight O R M r varpi)*
        atomExpectation p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv
          σ C a (.inr (pairExtra n j)) := by
  classical
  rw [numerator_atoms p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv]
  simp only [outputType, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hread (n : Fin M) (s : Source O R) := read_ne_output_node R C hRC recipient last n s j
  have hp := expectation_output_passive p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow
    fillerAction r varpi hr hv σ a
  simp only [readExtra] at hread
  simp only [outputExtra] at hp
  simp only [hread, if_false]
  simp [hp, rawObserve, extraObserve, Ne.symm hRC, atomPrior_mass, rawWeight, pairExtra]

end KM.ManyGateNetwork
