import KM.PartB.Prior
import KM.PartB.Tail

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
variable {H J k : ℕ}
open PartA.ShockBounds

theorem finiteStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) : FiniteStatement g H J b := by
  intro v i
  exact inferInstanceAs (Finite (TyB A H J b i))

omit [Fintype I] in
theorem omegaStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) (b : ℝ) : OmegaStatement A H J b := by
  intro hb hJ
  letI : NeZero J := ⟨hJ.ne'⟩
  have hu (w : SeqB A H J) : omega b w ≤ 2 * (dimB A : ℝ) * b := by
    unfold omega
    split_ifs with ht
    · calc
        _ ≤ ∑ _ : ActionProfile I A, 2 * b := Finset.sum_le_sum (fun c _ => (ht c).2)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dimB]; ring
    · positivity
  refine ⟨fun w => ⟨omega_nonneg _ _, hu w⟩,bigOmega_nonneg A H J b,?_⟩
  have hs : (avg fun w : SeqB A H J => omega b w) ≤ 2 * (dimB A : ℝ) * b := by
    calc
      _ ≤ avg (fun _ : SeqB A H J => 2 * (dimB A : ℝ) * b) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun w _ => hu w)) (by positivity)
      _ = _ := paper_avg_const (SeqB A H J) _
  unfold bigOmega
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ Fintype.card I)).trans_eq (by ring)

theorem normalStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) : NormalStatement g H J b := by
  intro v i w hw t ht _ a
  change payoffB g i a t = g i a
  change t i = Sum.inl w at ht
  simp [payoffB, ht, hw]

private theorem typical_probability (g : BaseGame I A) (H J : ℕ) (b : ℝ)
    (v : ValidData g H J b) (hI : 2 ≤ Fintype.card I) (hJ : 0 < J) :
    (gameB v).prior.eventMass {t | allTypical (A := A) (b := b) (H := H) (J := J) t} =
      (1 - atypicalMass A H J b) / (1 + bigOmega A H J b) := by
  letI : Fintype ((gameB v).State) := inferInstanceAs (Fintype (StateB A H J b))
  letI : NeZero J := ⟨hJ.ne'⟩
  let f (t : StateB A H J b) := if allTypical t then (1:ℝ) else 0
  have hs : (∑ t, mainMass t * f t) + atypicalMass A H J b = 1 := by
    rw [sum_main, atypicalMass, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (drawStatement_proved A H J).1.2
    apply Finset.sum_congr rfl
    intro w _
    have hw : allTypical (seqProfile w b) ↔ ¬ ∃ i, ¬typical b (w i) := by
      simp [allTypical, seqProfile]
    unfold f
    rw [hw]
    by_cases h : ∃ i, ¬typical b (w i) <;> simp only [h, ↓reduceIte, not_true_eq_false,
      not_false_eq_true, mul_one, mul_zero, zero_add, add_zero]
  rw [event_sum, ← eq_sub_of_add_eq hs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  change (if allTypical (A := A) (H := H) (J := J) (b := b) t then priorB t else 0) = _
  rw [mul_div_right_comm, ← main_eq_ite hI]
  by_cases ht : allTypical (A := A) (H := H) (J := J) (b := b) t
  · have hm : isMain (A := A) (H := H) (J := J) (b := b) t := fun i =>
      let ⟨w,h,_⟩ := ht i
      ⟨w,h⟩
    simp [f,ht,hm]
  · simp [f,ht]

private theorem tail_scale (n d W N b : ℝ) (hn : 0 ≤ n) (hd : 0 ≤ d) (hn' : 0 < N)
    (hb : 0 < b) (h : W ^ 2 / (4 * b ^ 3) ≤ N) :
    n * d * W ^ 2 / (4 * N * b ^ 2) ≤ n * d * b := by
  rw [div_le_iff₀ (by positivity)] at h ⊢
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hn hd)).trans_eq (by ring)

private theorem lower_bound (r Ω : ℝ) (hr : 0 ≤ r) (hΩ : 0 ≤ Ω) (ho : Ω ≤ 2 * r) :
    1 - 3*r ≤ (1-r)/(1+Ω) := by
  calc
    _ ≤ 1 - r - Ω := by linarith
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hr hΩ]

theorem elaborationStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) :
    ElaborationStatement g H J b := by
  intro hI hb hJ hN v r p
  have hu : atypicalMass A H J b ≤ r :=
    (tailStatement_proved A H J b (by omega) hb hJ).trans
      (tail_scale _ _ _ _ _ (by positivity) (by positivity) (by positivity) hb hN)
  have h1 : (1-r)/(1+bigOmega A H J b) ≤ p := by
    unfold p
    rw [typical_probability g H J b v hI hJ]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hu _) (one_add_bigOmega_pos A H J b).le
  obtain ⟨_,hΩ,ho⟩ := omegaStatement_proved A H J b hb hJ
  have hr : 0 ≤ r := by unfold r; positivity
  have h2 : 1 - 3*r ≤ p :=
    (lower_bound r _ hr hΩ (ho.trans_eq (by unfold r; ring))).trans h1
  refine ⟨h1,h2,?_⟩
  intro ε hε
  refine ⟨(by positivity : 0 ≤ 3*r).trans hε, (sub_le_sub_left hε 1).trans (h2.trans ?_)⟩
  letI : Fintype ((gameB v).State) := inferInstanceAs (Fintype (StateB A H J b))
  unfold p
  rw [event_sum, event_sum]
  apply Finset.sum_le_sum
  intro t _
  split_ifs with ht hn
  · exact le_rfl
  · exfalso
    apply hn
    intro i
    obtain ⟨w,hw,hw'⟩ := ht i
    rw [hw]
    exact normalStatement_proved g H J b v i w hw'
  · exact (gameB v).prior.nonneg _
  · exact le_rfl

end KM.PartB
