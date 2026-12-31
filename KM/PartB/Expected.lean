import KM.PartB.Interim
import KM.PartB.Prior

/-! ## Appendix A, conditional laws, expected payoffs and the BNE equivalence

Condition on the player's sequence in the restricted prior. Main-component
probabilities are computed in the experiment. For the other component we
sum the individual masses in eq:b_mass, with no division by the mass of
commitments. This includes typical sequences with zero commitment mass.
-/

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
variable {H J : ℕ} {b : ℝ} {g : BaseGame I A}

theorem main_weight (hI : 2 ≤ Fintype.card I) (hJ : 0 < J) (i : I) (w : SeqB A H J) :
    weightAt (b := b) inMain i w = unitMass A H J / (1 + bigOmega A H J b) := by
  rw [weightAt, ← mainAtStatement_proved A H J b hJ i w, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = .inl w
  · rw [if_pos ht, if_pos ht]
    exact main_eq_ite hI t
  · simp [ht]

theorem mainProbStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) :
    MainProbStatement g H J b := by
  intro hI hJ v i w
  rw [main_weight hI hJ, marginal_seq v hJ i w,
    div_div_div_cancel_right₀ (one_add_bigOmega_pos A H J b).ne']
  have h := mul_div_mul_left 1 (1 + omega b w) (unitMass_pos A H J hJ).ne'
  rwa [mul_one] at h

omit [Fintype I] in
theorem mainLawStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) (b : ℝ) : MainLawStatement A H J b := by
  intro hI hJ i w f
  letI : NeZero J := ⟨hJ.ne'⟩
  let p := rawPrior (SigB A J) H (fun _ : I => SigB A J)
  have hn :
      (∑ t, if t i = .inl w then inMain t * f t else 0) =
        (∑ t, if t i = w then p t * f (seqProfile t b) else 0) / (1 + bigOmega A H J b) := by
    calc
      _ = (∑ t, mainMass t * (if t i = .inl w then f t else 0)) / (1 + bigOmega A H J b) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t i = .inl w
        · rw [if_pos ht, if_pos ht, inMain, main_eq_ite hI, div_mul_eq_mul_div]
        · simp [ht]
      _ = _ := by
        rw [sum_main A H J b]
        refine congrArg (· / (1 + bigOmega A H J b)) ?_
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t i = w <;> simp [p, seqProfile, ht]
  rw [givenSeq, hn, main_weight hI hJ, obs_mass,
    div_div_div_cancel_right₀ (one_add_bigOmega_pos A H J b).ne']

omit [Fintype I] in
theorem commitmentLawStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) (b : ℝ) : CommitmentLawStatement A H J b := by
  intro hI i w hp
  rw [givenSeq, div_eq_iff hp.ne', one_mul, weightAt]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = .inl w
  · rw [if_pos ht, if_pos ht, inCom, com_eq_ite hI]
    by_cases hc : comMass t = 0
    · rw [hc, zero_div, zero_mul]
    · have hpos : 0 < comMass t :=
        lt_of_le_of_ne (comNonnegStatement_proved A H J b (castRaw t)) (Ne.symm hc)
      rw [if_pos (com_opponents hpos ht), mul_one]
  · simp [ht]

theorem mainPayoffStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) :
    MainPayoffStatement g H J b := by
  intro hI hJ v σ i a w
  rw [mainLawStatement_proved A H J b hI hJ]
  exact experiment_base_payoff (gameB v) g hJ (play v σ) i a w

/-- Partition the base-game numerator before dividing by the marginal. -/
theorem component_weighted (hI : 2 ≤ Fintype.card I) (hJ : 0 < J) (i : I)
    (w : SeqB A H J) (f : StateB A H J b → ℝ) :
    (∑ t, if t i = .inl w then priorB t * f t else 0) =
      weightAt (b := b) inMain i w * givenSeq inMain i w f +
        (∑ t, if t i = .inl w then comMass t * f t else 0) / (1 + bigOmega A H J b) := by
  have hp : 0 < weightAt (b := b) inMain i w := by
    rw [main_weight hI hJ]
    exact div_pos (unitMass_pos A H J hJ) (one_add_bigOmega_pos A H J b)
  rw [givenSeq, mul_div_cancel₀ _ hp.ne', Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = .inl w
  · simp only [if_pos ht, inMain, main_eq_ite hI]
    simp only [priorB_eq, add_div, add_mul, div_mul_eq_mul_div]
  · simp [ht]

variable (v : ValidData g H J b) (σ : (gameB v).Strategy)

/-- In the commitment component, the mass at each c multiplies g_i(a,c_{-i}).
No representative of a zero-probability commitment is needed. -/
theorem commitment_term (hI : 2 ≤ Fintype.card I) (hJ : 0 < J) (hc : Committed v σ)
    (i : I) (a : A i) (w : SeqB A H J) :
    (∑ t : StateB A H J b, if t i = .inl w then comMass t *
      F (gameB v) g (fun j => (σ j (t j)).mass) ⟨i,a⟩ else 0) / (1 + bigOmega A H J b) =
        weightAt (b := b) inMain i w * (if typical b w then G g i a (mean b w) else 0) := by
  rw [sum_com_at A H J b hJ i w _ (fun c => g i (Function.update c i a))
      (committed_base_value v σ hc i a w), main_weight hI hJ]
  by_cases ht : typical b w
  · rw [if_pos ht, if_pos ht, div_mul_eq_mul_div, G, Finset.mul_sum]
    simp only [mul_assoc]
  · rw [if_neg ht, if_neg ht, zero_div, mul_zero]

/-- The same expression arises from extra belief weights in the typical
case and a constant payoff shift in the atypical case. -/
theorem sequence_value (hI : 2 ≤ Fintype.card I) (hJ : 0 < J) (hc : Committed v σ)
    (i : I) (a : A i) (w : SeqB A H J) :
    (gameB v).interimPayoff σ i (.inl w) a =
      ((avg fun l : Fin (H+1) => G g i a (jointLaw (Q (play v σ)
        (pref w.1 (Nat.le_of_lt_succ l.isLt))))) + G g i a (mean b w)) / (1 + omega b w) := by
  rw [interim_sequence, component_weighted hI hJ, commitment_term v σ hI hJ hc,
    ← mul_add, mul_div_right_comm, mainProbStatement_proved g H J b hI hJ v i w,
    mainPayoffStatement_proved g H J b hI hJ v σ i a w]
  by_cases ht : typical b w
  · rw [if_pos ht, if_pos ht, add_zero, one_div_mul_eq_div]
  · simp only [if_neg ht, omega, add_zero, div_one, one_mul]

theorem expectedPayoffStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) :
    ExpectedPayoffStatement g H J b := by
  intro hI hJ v σ hc i a w
  rw [sequence_value v σ hI hJ hc, G_mean]
  simp only [(gLinearStatement_proved g i a).map_add, avg, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, ← add_div, div_div,
    one_div_mul_eq_div]

theorem terminalPayoffStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) :
    TerminalPayoffStatement g H J b := by
  intro hI hJ v σ hc i a w
  have hn : 0 < ((H : ℝ) + 1) * (1 + omega b w) :=
    mul_pos (by positivity) (one_add_omega_pos b w)
  rw [G_terminal, expectedPayoffStatement_proved g H J b hI hJ v σ hc i a w,
    one_div_mul_eq_div, mul_div_cancel₀ _ hn.ne']

theorem bneStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) : BneStatement g H J b := by
  intro hI hJ v σ
  have he (hc : Committed v σ) (i : I) (w : SeqB A H J) (a c : A i) :
      G g i c (X b (play v σ) (extend w.1 w.2)) ≤ G g i a (X b (play v σ) (extend w.1 w.2)) ↔
        (gameB v).interimPayoff σ i (.inl w) c ≤ (gameB v).interimPayoff σ i (.inl w) a := by
    have hn : 0 < ((H : ℝ) + 1) * (1 + omega b w) :=
      mul_pos (by positivity) (one_add_omega_pos b w)
    simp only [terminalPayoffStatement_proved g H J b hI hJ v σ hc, mul_le_mul_iff_right₀ hn]
  constructor
  · intro h
    have hc := isBNE_committed v σ h
    exact ⟨hc, fun i w a ha c => (he hc i w a c).mpr (h i (.inl w) a ha c)⟩
  · rintro ⟨hc,hs⟩ i (w | x) a ha c
    · exact (he hc i w a c).mp (hs i w a ha c)
    · exact committed_optimal v σ hc i x a ha c

end KM.PartB
