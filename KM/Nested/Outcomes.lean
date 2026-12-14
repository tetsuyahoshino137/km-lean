import KM.Nested.ProofTargets
import KM.Nested.PriorSupport

/-! Split the actual outcome law by the two parts of the prior. The added
part has the same total mass under both strategies, possibly zero. -/
noncomputable section
open Classical
namespace KM.Nested

variable {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]

theorem extra_nonneg_test {N J : ℕ} {f : RawState A N J → ℝ} (b : ℝ)
    (hf : ∀ t, 0 ≤ f t) : 0 ≤ extra b f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun c _ => mul_nonneg (added_nonneg b i w c) (hf _)

theorem outcomeSplitStatement_proved : OutcomeSplitStatement A := by
  intro N J _ _ g b E σ
  let kernel (a : ActionProfile I A) (t : RawState A N J) :=
    independentAction I A (fun i => E.extend σ i (t i)) a
  refine ⟨fun a => extra b (kernel a), fun a => extra_nonneg_test A b
    (fun t => (independentAction I A (fun i => E.extend σ i (t i))).nonneg a), ?_, ?_⟩
  · have hk (t : RawState A N J) : ∑ a, kernel a t = 1 :=
      (independentAction I A (fun i => E.extend σ i (t i))).finite_total
    rw [← extra_sum b kernel]
    simp only [hk, extra, mul_one, R]
  · funext a
    have h := transfer E (kernel a)
    have hk (t : ActiveState A b N J) :
        kernel a (unpack t) = ∏ i, σ i (t i) (a i) := by
      change (∏ i, E.extend σ i (t i).val (a i)) = _
      simp only [Experiment.extend_act]
    simp only [hk] at h
    change (∑' t : ActiveState A b N J, E.prior t * ∏ i, σ i (t i) (a i)) = _
    rw [tsum_fintype]
    exact h

/-- TV of a common mixture. No division by the extra mass is needed. -/
theorem mixture_distance {D : Type} [Fintype D] {p q f g : D → ℝ} {r : ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hs : ∑ a, f a = r) (ht : ∑ a, g a = r) (hr : 0 ≤ r) :
    tv (addedOutcome p f r) (addedOutcome q g r) ≤ (tv p q + r) / (1+r) := by
  have hp : 0 < 1+r := by linarith
  have point (a : D) : |addedOutcome p f r a - addedOutcome q g r a| ≤
      (|p a - q a| + (f a + g a)) / (1+r) := by
    rw [addedOutcome, addedOutcome, ← sub_div, abs_div, abs_of_pos hp,
      show p a + f a - (q a + g a) = p a - q a + (f a - g a) by ring]
    apply div_le_div_of_nonneg_right _ hp.le
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    exact abs_le.mpr ⟨by linarith [hf a], by linarith [hg a]⟩
  unfold tv
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => point a))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, hs, ht]
  ring

end KM.Nested
