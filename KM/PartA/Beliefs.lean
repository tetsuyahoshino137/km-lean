import KM.PartA.Payoffs
import KM.PartA.Experiment

noncomputable section
open Classical
namespace KM.PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

theorem uniform_signal {H J : ℕ} [NeZero J] (i : I) (u : Ty A H J i) (l : Fin (H+1)) :
    (∑ t, if t i = u then rawGiven (Sig A J) H (Priv A J) l t else 0) =
      1 / (Fintype.card (Ty A H J i) : ℝ) := by
  refine Eq.trans ?_ ((conditionalTypesStatement_proved (Sig A J) H (Priv A J)).1 l i u)
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = u <;> simp [ht]

theorem posteriorStatement_proved (g : BaseGame I A) (W : ℝ) (H J : ℕ) :
    PosteriorStatement g W H J := by
  intro hJ v i u l
  letI : NeZero J := ⟨hJ.ne'⟩
  have hm : (gameA g W H J v).marginal i u = 1 / (Fintype.card (Ty A H J i) : ℝ) :=
    v.uniform i u
  have hp : 0 < (gameA g W H J v).marginal i u := v.positive i u
  have h := uniform_signal i u l
  rw [posterior, lengthObs, h, ← hm, div_right_comm, div_self hp.ne']

theorem avg_times {B : Type} [Fintype B] (f : B → ℝ) (c : ℝ) :
    avg f * c = avg (fun b => f b * c) := by
  simp only [avg, div_mul_eq_mul_div, Finset.sum_mul]

/-- Conditional on the length and the observation, the common prefix is
fixed. Summing over all other observations gives the product of averages. -/
theorem slice_given {H J : ℕ} [NeZero J] (σ : ∀ i, Ty A H J i → DiscreteProb (A i))
    (i : I) (u : Ty A H J i) (a : ∀ j : {j : I // j ≠ i}, A j) (l : Fin (H+1)) :
    (∑ t, if t i = u then rawGiven (Sig A J) H (Priv A J) l t * oppPlay σ i a t else 0) =
      (∑ t, if t i = u then rawGiven (Sig A J) H (Priv A J) l t else 0) *
        ∏ j : {j : I // j ≠ i}, Q σ (pref u.1 (Nat.le_of_lt_succ l.isLt)) j (a j) := by
  rw [uniform_signal i u l]
  simp only [rawGiven, avg_times, paper_avg_ite, paper_avg_sum]
  rw [← avg_fiberWeight_mul u (Nat.le_of_lt_succ l.isLt)
    (fun s => ∏ j : {j : I // j ≠ i}, Q σ s j (a j))]
  apply congrArg avg
  funext r
  refine Eq.trans ?_ (slice_prod_sum (T := Ty A H J) (fun _ => fiberWeight r) i u
    (fun j t => σ j t (a j)))
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = u <;> simp only [ht, if_true, if_false]
  rfl

theorem beliefStatement_proved (g : BaseGame I A) (W : ℝ) (H J : ℕ) :
    BeliefStatement g W H J := by
  intro hJ v σ i u a
  letI : NeZero J := ⟨hJ.ne'⟩
  let b := fun l : Fin (H+1) => ∏ j : {j : I // j ≠ i},
    Q σ (pref u.1 (Nat.le_of_lt_succ l.isLt)) j (a j)
  calc
    _ = ∑ l : Fin (H+1), posterior v i u l * b l := by
      unfold belief
      simp only [rawPrior, avg_times, paper_avg_ite, paper_avg_sum, slice_given]
      rw [avg, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Finset.sum_div, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      unfold posterior lengthObs b
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    _ = _ := by
      simp only [posteriorStatement_proved g W H J hJ v, one_div_mul_eq_div,
        ← Finset.sum_div, avg, Fintype.card_fin, Nat.cast_add, Nat.cast_one, b]

theorem expectedPayoffStatement_proved (g : BaseGame I A) (W : ℝ) (H J : ℕ) :
    ExpectedPayoffStatement g W H J :=
  expected_of_belief g W H J (beliefStatement_proved g W H J)

theorem cumulativeStatement_proved (g : BaseGame I A) (W : ℝ) (H J : ℕ) :
    CumulativeStatement g W H J :=
  cumulative_of_expected g W H J (expectedPayoffStatement_proved g W H J)

theorem bneStatement_proved (g : BaseGame I A) (W : ℝ) (H J : ℕ) :
    BneStatement g W H J :=
  bne_of_cumulative g W H J (cumulativeStatement_proved g W H J)

theorem emptyOutcomeStatement_proved (g : BaseGame I A) (W : ℝ) (H J : ℕ) :
    EmptyOutcomeStatement g W H J := by
  intro hJ v σ s
  letI : NeZero J := ⟨hJ.ne'⟩
  let E := gameA g W H J v
  letI : ∀ j, Fintype (E.Types j) := fun j => inferInstanceAs (Fintype (Ty A H J j))
  have hshare {l : ℕ} (r : Word (Sig A J) l) : shares s r :=
    ⟨Nat.zero_le l, funext fun x => Fin.elim0 x⟩
  funext a
  change mu σ s a = E.outcomeMass σ a
  rw [Elaboration.outcomeMass, tsum_fintype]
  change mu σ s a = ∑ t, rawPrior (Sig A J) H (Priv A J) t * ∏ i, σ i (t i) (a i)
  simp only [mu, sharedJoint, sharedProb, if_pos (hshare _), paper_avg_const, div_one,
    rawPrior, rawGiven, avg_times, paper_avg_sum]

end KM.PartA
