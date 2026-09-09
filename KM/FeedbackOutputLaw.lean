import KM.FiniteComponentMergeNormalization

/-! Actual joint opponent laws on a finite output-label block and their
payoff expectation errors. No equilibrium assumptions are used. -/
noncomputable section
namespace KM.FeedbackOutputLaw
open scoped BigOperators
local instance outputLawPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

theorem payoff_expectation_tv {X : Type} [Fintype X] (p q v : X → ℝ)
    (G : ℝ) (hv : ∀ x, |v x| ≤ G) :
    |(∑ x, p x * v x) - ∑ x, q x * v x| ≤ 2 * G * tv p q := by
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  calc
    |∑ x, (p x - q x) * v x| ≤ ∑ x, |(p x-q x)*v x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |p x-q x| * G := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv x) (abs_nonneg _)
    _ = 2 * G * tv p q := by rw [← Finset.sum_mul]; unfold tv; ring

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) {B : Type} [Fintype B] (output : B → E.State)
local instance outputLawIndexDecidableEq : DecidableEq I := Classical.decEq I

def mass : ℝ := ∑ b, E.prior (output b)

def unnormalized (σ : E.Strategy) (i : I) (a : E.OpponentAction i) : ℝ :=
  ∑ b, E.prior (output b) * ∏ j : {j : I // j ≠ i}, σ j (output b j) (a j)

theorem unnormalized_nonneg (σ : E.Strategy) (i : I) (a : E.OpponentAction i) :
    0 ≤ unnormalized E output σ i a :=
  Finset.sum_nonneg (fun b _ => mul_nonneg (E.prior.nonneg _) (Finset.prod_nonneg
    (fun j _ => (σ j (output b j)).nonneg (a j))))

theorem unnormalized_total (σ : E.Strategy) (i : I) :
    (∑ a, unnormalized E output σ i a) = mass E output := by
  unfold unnormalized mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum]
  have hp := (independentAction {j : I // j ≠ i} (fun j => A j)
    (fun j => σ j (output b j))).finite_total
  change (∑ a : E.OpponentAction i, ∏ j : {j : I // j ≠ i}, σ j (output b j) (a j)) = 1 at hp
  rw [hp,mul_one]

/-- The actual probability vector obtained by conditioning on the labels.
For injective output, this is the law conditional on their full-state event. -/
def law (hmass : 0 < mass E output) (σ : E.Strategy) (i : I) :
    DiscreteProb (E.OpponentAction i) :=
  NoisePrior.ofFinite (fun a => unnormalized E output σ i a / mass E output)
    ⟨fun a => div_nonneg (unnormalized_nonneg E output σ i a) hmass.le, by
      rw [← Finset.sum_div, unnormalized_total, div_self hmass.ne']⟩

theorem weighted_expectation (hmass : 0 < mass E output) (σ : E.Strategy) (i : I)
    (v : E.OpponentAction i → ℝ) :
    (∑ b, E.prior (output b) * ∑ a,
      (∏ j : {j : I // j ≠ i}, σ j (output b j) (a j)) * v a) =
      mass E output * ∑ a, law E output hmass σ i a * v a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ b, E.prior (output b) * ((∏ j : {j : I // j ≠ i}, σ j (output b j) (a j)) * v a)) =
    mass E output * ((unnormalized E output σ i a / mass E output) * v a)
  simp only [← mul_assoc, ← Finset.sum_mul]
  change unnormalized E output σ i a * v a = _
  field_simp [hmass.ne']

/-- The whole joint distribution is compared; no product assumption on target. -/
theorem weighted_expectation_error (hmass : 0 < mass E output) (σ : E.Strategy) (i : I)
    (v target : E.OpponentAction i → ℝ) (G : ℝ) (hv : ∀ a, |v a| ≤ G) :
    |(∑ b, E.prior (output b) * ∑ a,
      (∏ j : {j : I // j ≠ i}, σ j (output b j) (a j)) * v a) -
      mass E output * ∑ a, target a * v a| ≤
      2 * mass E output * G * tv (law E output hmass σ i) target := by
  rw [weighted_expectation E output hmass σ i v, ← mul_sub, abs_mul, abs_of_pos hmass]
  have he := mul_le_mul_of_nonneg_left
    (payoff_expectation_tv (law E output hmass σ i) target v G hv) hmass.le
  convert he using 1 <;> ring

end KM.FeedbackOutputLaw
