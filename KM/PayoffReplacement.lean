import KM.ManyGateInterfaces

/-! Replacing finite payoff tables while keeping the actual player set,
types, common prior, and strictly positive marginals unchanged. -/
noncomputable section
namespace KM.Elaboration
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
local instance replacementIndexDecidableEq : DecidableEq I := Classical.decEq I

private theorem finite_payoff_bound (u : I → ActionProfile I A → E.State → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i a t, |u i a t| ≤ M := by
  refine ⟨∑ i, ∑ a, ∑ t, |u i a t|, by positivity, ?_⟩
  intro i a t
  calc
    |u i a t| ≤ ∑ v, |u i a v| := Finset.single_le_sum (f := fun v => |u i a v|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
    _ ≤ ∑ b, ∑ v, |u i b v| := Finset.single_le_sum (f := fun b => ∑ v, |u i b v|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ a)
    _ ≤ ∑ j, ∑ b, ∑ v, |u j b v| := Finset.single_le_sum
      (f := fun j => ∑ b, ∑ v, |u j b v|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
      (Finset.mem_univ i)

def replacePayoff (u : I → ActionProfile I A → E.State → ℝ) : Elaboration I A where
  Types := E.Types
  countable_types := E.countable_types
  prior := E.prior
  positive_marginal := E.positive_marginal
  payoff := u
  payoff_bounded := finite_payoff_bound E u

instance replacePayoff_types_fintype (u : I → ActionProfile I A → E.State → ℝ) (i : I) :
    Fintype ((E.replacePayoff u).Types i) := inferInstanceAs (Fintype (E.Types i))

theorem replacePayoff_finite (u : I → ActionProfile I A → E.State → ℝ) :
    (E.replacePayoff u).IsFinite := fun _ => inferInstance

theorem replacePayoff_bne_exists [∀ i, Nonempty (A i)]
    (u : I → ActionProfile I A → E.State → ℝ) :
    ∃ σ, (E.replacePayoff u).IsBNE σ :=
  (E.replacePayoff u).bne_exists (E.replacePayoff_finite u)

theorem replacePayoff_numerator_eq (u : I → ActionProfile I A → E.State → ℝ)
    (σ : E.Strategy) (i : I) (ti : E.Types i) (a : A i)
    (hkeep : ∀ t : E.State, t i = ti → ∀ v, u i v t = E.payoff i v t) :
    (E.replacePayoff u).expectedPayoffNumerator σ i ti a = E.expectedPayoffNumerator σ i ti a := by
  unfold expectedPayoffNumerator
  apply tsum_congr
  intro t
  unfold interimNumerator
  by_cases ht : t i = ti
  · simp only [replacePayoff, if_pos ht]
    congr 1
    unfold payoffAtState
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    exact hkeep t ht _
  · simp [replacePayoff, ht]

theorem replacePayoff_normal (u : I → ActionProfile I A → E.State → ℝ)
    (g : BaseGame I A) (i : I) (ti : E.Types i) (hn : E.IsNormal g i ti)
    (hkeep : ∀ t : E.State, t i = ti → ∀ v, u i v t = E.payoff i v t) :
    (E.replacePayoff u).IsNormal g i ti := by
  intro t ht hp a
  exact (hkeep t ht a).trans (hn t ht hp a)

end KM.Elaboration
