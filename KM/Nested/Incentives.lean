import KM.Nested.Prior
import KM.Nested.Commitments

/-!
# From the common prior to list optimality

We keep the original marginal z, the extra mass on the list's fiber, and
the global normalizer visible until we divide by the actual marginal.
-/
noncomputable section
open Classical
namespace KM.Nested

variable {I : Type} {A : I → Type} {N J : ℕ} [Fintype I] [∀ i, Fintype (A i)]
variable {b : ℝ} {g : BaseGame I A} (E : Experiment g b N J)

theorem list_numerator (σ : E.game.Strategy) (i : I) (w : Word A N J) (a : A i) :
    (∑' t : E.game.State, E.game.interimNumerator σ i (E.list i w) a t) =
      (draw (fun x => listTest E σ i w a (allLists x)) + extra b (listTest E σ i w a)) /
        (1 + R A b N J) := by
  rw [← transfer E (listTest E σ i w a)]
  change (∑' t : ActiveState A b N J, E.game.interimNumerator σ i (E.list i w) a t) = _
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t i = E.list i w
  · have hw : unpack t i = .inl w := congrArg Subtype.val ht
    rw [Elaboration.interimNumerator, if_pos ht, listTest, if_pos hw]
    change E.prior t * (∑ p : E.game.OpponentAction i,
      (∏ j, σ j.val (t j.val) (p j)) * tablePay g b i (E.game.insertAction i a p) (unpack t i)) = _
    rw [hw]
    simp only [unpack, Experiment.extend_act]
  · have hw : unpack t i ≠ .inl w := fun h => ht (Subtype.ext h)
    rw [Elaboration.interimNumerator, if_neg ht, listTest, if_neg hw, mul_zero]

theorem X_payoff (g : BaseGame I A) (b : ℝ) (σ : Policy A N J)
    (i : I) (w : Word A N J) (a : A i) :
    V g i a (fun c => X b σ N w c / N) =
      avg (fun k : Fin N => V g i a (P σ k.val w)) + V g i a (v b w) := by
  simp only [V, X_final b σ w, add_mul, Finset.sum_add_distrib,
    avg_sum, avg_mul_const]

variable [NeZero N] [NeZero J]

theorem list_pay : ListPayStatement E := by
  intro σ i w a
  let f : Opp A i → ℝ := fun p => tablePay g b i (E.game.insertAction i a p) (.inl w)
  let kappa : ℝ := if Regular b w then 0 else V g i a (v b w)
  have hf (c : ∀ j, A j) :
      f (fun j => c j.val) = g i (Function.update c i a) + kappa := by
    by_cases h : Regular b w <;> simp [f, tablePay, insert_update, kappa, h]
  have hp (k : Fin N) : (∑ c, P (E.lists σ) k.val w c) = 1 :=
    (jointLaw_isProbability (fun j => Q_prob (E.lists σ) k.val w j)).2
  have h := draw_opponents (E.lists σ) i w f
  simp only [listTest, allLists, Sum.inl.injEq, Experiment.extend_list]
  refine h.trans ?_
  simp only [hf, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp,
    one_mul, avg_add, avg_const, V, kappa]

theorem actual_list_marginal (i : I) (w : Word A N J) :
    E.game.marginal i (E.list i w) =
      z A N J * (1 + if Regular b w then Lambda b w else 0) / (1 + R A b N J) := by
  change typeMarginal I E.prior i (E.list i w) = _
  rw [restricted_marginal E.prior E.canon]
  exact congrArg (fun r => r / (1 + R A b N J)) (list_marginal A N J b i w)

theorem interim : InterimStatement E := by
  intro σ hσ i w a
  rw [Elaboration.interimPayoff, list_numerator, actual_list_marginal,
    list_pay E σ i w a, extra_pay E σ hσ i w a, X_payoff,
    div_div_div_cancel_right₀ (normalizer_pos A b N J).ne', ← mul_add,
    mul_div_mul_left _ _ (list_weight_pos A N J).ne']
  by_cases hw : Regular b w <;> simp [hw]

theorem incentives : IncentivesStatement E := by
  intro σ hσ i w a ha d
  have h := hσ i (E.list i w) a ha d
  rw [interim E σ hσ i w d, interim E σ hσ i w a,
    div_le_div_iff_of_pos_right (list_denominator_pos b w)] at h
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  apply (div_le_div_iff_of_pos_right hN).mp
  simpa only [V, div_mul_eq_mul_div, Finset.sum_div] using h

end KM.Nested
