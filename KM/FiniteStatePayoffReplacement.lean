import KM.PayoffReplacement

/-! Atomwise expectation for an arbitrary payoff replacement on a finite
observation model. The replacement need not equal the original atom tables. -/
noncomputable section
namespace KM.FiniteStateBuilder
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  {T : I → Type} [∀ i, Fintype (T i)] {Ω : Type} [Fintype Ω]
local instance replacementStateIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance replacementStatePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb Ω) (observe : Ω → ∀ i, T i)
  (hreach : ∀ i ti, ∃ ω, observe ω i = ti ∧ 0 < p ω)
  (u : I → ActionProfile I A → Ω → ℝ)
  (v : I → ActionProfile I A → (∀ i, T i) → ℝ)

theorem replacement_numerator_atoms
    (σ : (build p observe hreach u).Strategy) (i : I) (ti : T i) (a : A i) :
    ((build p observe hreach u).replacePayoff v).expectedPayoffNumerator σ i ti a =
      ∑ ω, if observe ω i = ti then p ω *
        (∑ b : (build p observe hreach u).OpponentAction i,
          (∏ j : {j : I // j ≠ i}, σ j (observe ω j) (b j)) *
            v i ((build p observe hreach u).insertAction i a b) (observe ω)) else 0 := by
  classical
  unfold Elaboration.expectedPayoffNumerator
  rw [tsum_fintype]
  have h := build_expectation p observe hreach u
    (fun t => if t i = ti then
      ∑ b : (build p observe hreach u).OpponentAction i,
        (∏ j : {j : I // j ≠ i}, σ j (t j) (b j)) *
          v i ((build p observe hreach u).insertAction i a b) t else 0)
  simp only [mul_ite, mul_zero] at h
  convert h using 1

end KM.FiniteStateBuilder
