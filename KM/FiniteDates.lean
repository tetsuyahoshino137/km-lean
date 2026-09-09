import KM.Model

/-! Finite-sum core of `lem:prior_identity` and its n-player extension,
TeX 443–455 and 894–920. A shared path is averaged only after taking the
product of the conditional probabilities. No factorization across that
shared randomness is assumed. Construction of the prefix information
structure and its conditional probability formulas remain separate. -/
noncomputable section
namespace KM.FiniteDates
open scoped BigOperators
variable {I Ω : Type*} [Fintype I] [Fintype Ω]
local instance finiteDatesDecidableEq : DecidableEq I := Classical.decEq I
variable {Dates : I → Type*} [∀ i, Fintype (Dates i)]

/-- Independent dates, conditional on one fixed path. -/
theorem independent_date_sum (x : ∀ i, Dates i → ℝ) :
    (∑ k : ∀ i, Dates i, ∏ i, x i (k i)) = ∏ i, ∑ k, x i k := by
  exact (Fintype.prod_sum x).symm

/-- Arbitrary many players and arbitrary common path weights. -/
theorem shared_path_date_identity (p : Ω → ℝ)
    (dateWeight : ∀ i, Dates i → ℝ) (x : ∀ i, Dates i → Ω → ℝ) :
    (∑ ω, p ω * ∑ k : ∀ i, Dates i,
      ∏ i, dateWeight i (k i) * x i (k i) ω) =
    ∑ ω, p ω * ∏ i, ∑ k, dateWeight i k * x i k ω := by
  apply Finset.sum_congr rfl
  intro ω _
  exact congrArg (fun z => p ω * z)
    (independent_date_sum (fun i k => dateWeight i k * x i k ω))

/-- The identity survives conditioning on any event of the shared path.
The product over opponents stays inside the conditional expectation.
Positive event mass is needed to interpret this quotient as a conditional
expectation; the algebraic identity itself holds even for zero mass. -/
theorem conditional_shared_path_date_identity (p : Ω → ℝ) (event : Ω → Prop)
    [DecidablePred event] (dateWeight : ∀ i, Dates i → ℝ)
    (x : ∀ i, Dates i → Ω → ℝ) :
    (∑ ω, if event ω then p ω * ∑ k : ∀ i, Dates i,
      ∏ i, dateWeight i (k i) * x i (k i) ω else 0) /
      (∑ ω, if event ω then p ω else 0) =
    (∑ ω, if event ω then p ω * ∏ i, ∑ k, dateWeight i k * x i k ω else 0) /
      (∑ ω, if event ω then p ω else 0) := by
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs
  · exact congrArg (fun z => p ω * z)
      (independent_date_sum (fun i k => dateWeight i k * x i k ω))
  · rfl

/-- Uniform dates reproduce the exact date averages 1/N Σ_k x_i(k). -/
theorem uniform_date_average {N : ℕ} (x : I → Fin N → Ω → ℝ) (ω : Ω) (i : I) :
    (∑ k : Fin N, (1 / (N : ℝ)) * x i k ω) =
      (∑ k : Fin N, x i k ω) / (N : ℝ) := by
  rw [← Finset.mul_sum]
  ring

#print axioms shared_path_date_identity
#print axioms conditional_shared_path_date_identity
end KM.FiniteDates
