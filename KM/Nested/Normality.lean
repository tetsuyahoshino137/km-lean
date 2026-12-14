import KM.Nested.Outcomes
import KM.Nested.Draw
import KM.Nested.Moment
import KM.Nested.Parameters

/-! A union bound on the original draw, transported to the supported state
space. No claim that every irregular or committed type is nonnormal is needed. -/
noncomputable section
open Classical
namespace KM.Nested
variable {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]

theorem irregularStatement_proved : IrregularStatement A := by
  intro N J hN hJ b hb hc
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero J := ⟨hJ.ne'⟩
  let bad (w : Word A N J) (c : ActionProfile I A) : ℝ :=
    if 0 ≤ v b w c ∧ v b w c ≤ 2*b then 0 else 1
  have hnn (w : Word A N J) (c) : 0 ≤ bad w c := by unfold bad; split <;> norm_num
  have hp (x : I → Word A N J) : (if ∀ i, Regular b (x i) then (0:ℝ) else 1) ≤
      ∑ i, ∑ c, bad (x i) c := by
    split
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _
    · rename_i h
      obtain ⟨i, hi⟩ := not_forall.mp h
      obtain ⟨c, hc'⟩ := not_forall.mp hi
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j => ∑ d, bad (x j) d)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (fun d _ => hnn (x i) d) (Finset.mem_univ c))
      simp [bad, hc']
  have hcell (i : I) (c : ActionProfile I A) :
      draw (fun x : I → Word A N J => bad (x i) c) ≤ b := by
    rw [draw_marginal i (fun w => bad w c)]
    exact (chebyshevStatement_proved A N J hN hJ b hb c).trans hc
  refine (draw_mono hp).trans ?_
  simp only [draw_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => hcell i c).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, risk, mul_assoc]

private theorem good_lists {N J : ℕ} {b : ℝ} {g : BaseGame I A} (E : Experiment g b N J) :
    draw (fun x : I → Word A N J => if ∀ i, Regular b (x i) then 1 else 0) /
      (1 + R A b N J) ≤ E.game.prior.eventMass {t | ∀ i, E.game.IsNormal g i (t i)} := by
  let f (t : RawState A N J) : ℝ :=
    if ∀ i, ∃ w, t i = .inl w ∧ Regular b w then 1 else 0
  have hf (t : RawState A N J) : 0 ≤ f t := by unfold f; split <;> norm_num
  have hl (x : I → Word A N J) : f (allLists x) =
      if ∀ i, Regular b (x i) then 1 else 0 := by simp [f, allLists]
  have htrue (t : ActiveState A b N J) (h : ∀ i, ∃ w, unpack t i = .inl w ∧ Regular b w) :
      ∀ i, E.game.IsNormal g i (t i) := by
    intro i
    obtain ⟨w,he,hr⟩ := h i
    have ht : t i = E.list i w := Subtype.ext he
    rw [ht]
    exact normal E i w hr
  have htest := transfer E f
  simp_rw [hl] at htest
  refine le_trans (b := ∑ t : ActiveState A b N J, E.prior t * f (unpack t)) ?_ ?_
  · rw [htest]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (extra_nonneg_test A b hf))
      (normalizer_pos A b N J).le
  · unfold DiscreteProb.eventMass
    letI : Fintype E.game.State := inferInstanceAs (Fintype (ActiveState A b N J))
    rw [tsum_fintype]
    apply Finset.sum_le_sum
    intro t _
    simp only [Set.mem_setOf_eq, f]
    by_cases h : ∀ i, ∃ w, unpack t i = .inl w ∧ Regular b w
    · rw [if_pos h, if_pos (htrue t h), mul_one]; exact le_rfl
    · rw [if_neg h, mul_zero]
      split
      · exact E.prior.nonneg t
      · exact le_rfl

theorem normalBoundStatement_proved : NormalBoundStatement A := by
  intro N J hN hJ b hb hc g E
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero J := ⟨hJ.ne'⟩
  have hd := normalizer_pos A b N J
  have hr := R_nonneg A b N J
  have hn : 0 ≤ risk A b := by unfold risk; positivity
  constructor
  · have complement :
        draw (fun x : I → Word A N J => if ∀ i, Regular b (x i) then 1 else 0) +
        draw (fun x : I → Word A N J => if ∀ i, Regular b (x i) then 0 else 1) = 1 := by
      rw [← draw_add]
      refine Eq.trans ?_ (draw_const (A := A) (N := N) (J := J) 1)
      congr 1
      funext x
      split <;> norm_num
    have hgood := (div_le_iff₀ hd).mp (good_lists A E)
    rw [le_div_iff₀ hd]
    linarith only [hgood, complement, irregularStatement_proved A N J hN hJ b hb hc]
  · rw [div_le_iff₀ hd]
    nlinarith [(massBoundStatement_proved A N J hJ b hb).2, mul_nonneg hn hr]

end KM.Nested
