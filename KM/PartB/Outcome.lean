import KM.PartB.Prior
import KM.PartB.EventTargets

/-!
## Outcomes in the main component and under the common prior

The empty shared word imposes no restriction on the experiment. Under
the normalized prior we first condition on the component, then restore
its probability. The second component may have zero probability.
-/

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
variable {H J : ℕ} {b : ℝ} {g : BaseGame I A}

private theorem avg_mul_const {T : Type} [Fintype T] (f : T → ℝ) (x : ℝ) :
    avg f * x = avg (fun t => f t * x) := by
  rw [avg, avg, div_mul_eq_mul_div, Finset.sum_mul]

/-- The empty-word part of the argument of PartA/Beliefs.lean, with the
experiment's law on the right. Here the last observation is a full signal. -/
private theorem mu_empty_experiment (σ : Policy A H J) (hJ : 0 < J) (a : ActionProfile I A) :
    mu σ Fin.elim0 a = ∑ s : ∀ i, SeqTy A H J i,
      rawPrior (SigB A J) H (fun _ : I => SigB A J) s * ∏ i, σ i (s i) (a i) := by
  letI : NeZero J := ⟨hJ.ne'⟩
  have hshare {l : ℕ} (r : Word (SigB A J) l) : shares Fin.elim0 r :=
    ⟨Nat.zero_le l, funext fun x => Fin.elim0 x⟩
  simp only [mu, sharedJoint, sharedProb, if_pos (hshare _), paper_avg_const, div_one,
    rawPrior, rawGiven, avg_mul_const, paper_avg_sum]

/-- Joint mass of an action profile in an unnormalized component. -/
private def componentAction (v : ValidData g H J b) (σ : (gameB v).Strategy)
    (p : StateB A H J b → ℝ) (a : ActionProfile I A) :=
  ∑ t, p t * ∏ i, σ i (t i) (a i)

private theorem component_nonneg (v : ValidData g H J b) (σ : (gameB v).Strategy)
    (p : StateB A H J b → ℝ) (hp : ∀ t, 0 ≤ p t) (a : ActionProfile I A) :
    0 ≤ componentAction v σ p a :=
  Finset.sum_nonneg fun t _ => mul_nonneg (hp t)
    (Finset.prod_nonneg fun i _ => (σ i (t i)).nonneg (a i))

private theorem component_total (v : ValidData g H J b) (σ : (gameB v).Strategy)
    (p : StateB A H J b → ℝ) :
    (∑ a, componentAction v σ p a) = ∑ t, p t := by
  unfold componentAction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum]
  change p t * (∑ a, independentAction I A (fun i => σ i (t i)) a) = p t
  rw [DiscreteProb.finite_total, mul_one]

/-- The factor 1/(1+Ω) cancels from numerator and denominator. -/
private theorem onEvent_component (v : ValidData g H J b) (σ : (gameB v).Strategy)
    (B : StateB A H J b → Prop) (p : StateB A H J b → ℝ)
    (hp : ∀ t, (if B t then priorB t else 0) = p t / (1 + bigOmega A H J b))
    (a : ActionProfile I A) :
    onEvent v σ B a = componentAction v σ p a / ∑ t, p t := by
  have hnum :
      (∑ t, if B t then priorB t * ∏ i, σ i (t i) (a i) else 0) =
        componentAction v σ p a / (1 + bigOmega A H J b) := by
    rw [componentAction, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    rw [← div_mul_eq_mul_div, ← hp]
    simp only [ite_mul, zero_mul]
  have hden : (∑ t, if B t then priorB t else 0) = (∑ t, p t) / (1 + bigOmega A H J b) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => hp t
  rw [onEvent, hnum, hden, div_div_div_cancel_right₀ (one_add_bigOmega_pos A H J b).ne']

theorem mainOutcomeStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) :
    MainOutcomeStatement g H J b := by
  intro hI hJ v σ
  funext a
  rw [onEvent_component v σ isMain mainMass (main_eq_ite hI), sum_main_total A H J b hJ,
    div_one, componentAction, sum_main A H J b, mu_empty_experiment _ hJ]
  rfl

private theorem commitment_outcome (hI : 2 ≤ Fintype.card I) (hJ : 0 < J)
    (v : ValidData g H J b) (σ : (gameB v).Strategy) (q : DiscreteProb (ActionProfile I A)) :
    IsProbability (nu v σ q) ∧ ∀ a, componentAction v σ comMass a =
      bigOmega A H J b * nu v σ q a := by
  have hn := component_nonneg v σ comMass
    (fun t => comNonnegStatement_proved A H J b (castRaw t))
  have ht := (component_total v σ comMass).trans (sum_com A H J b hJ)
  by_cases h : 0 < bigOmega A H J b
  · have he (a : ActionProfile I A) :
        nu v σ q a = componentAction v σ comMass a / bigOmega A H J b := by
      rw [nu, if_pos h, onEvent_component v σ (fun t => ¬ isMain t) comMass,
        sum_com A H J b hJ]
      intro t
      refine Eq.trans ?_ (com_eq_ite hI t)
      by_cases ht : isMain t <;> simp [ht]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a
      rw [he]
      exact div_nonneg (hn a) h.le
    · simp only [he, ← Finset.sum_div, ht, div_self h.ne']
    · intro a
      rw [he, mul_div_cancel₀ _ h.ne']
  · have hz := le_antisymm (le_of_not_gt h) (bigOmega_nonneg A H J b)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hn a)).mp (ht.trans hz)
    rw [nu, if_neg h]
    refine ⟨⟨q.nonneg, q.finite_total⟩, ?_⟩
    intro a
    rw [hz, zero_mul]
    exact hzero a (Finset.mem_univ _)

theorem outcomeStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) :
    OutcomeStatement g H J b := by
  intro hI hJ v σ q
  obtain ⟨hp, hc⟩ := commitment_outcome hI hJ v σ q
  refine ⟨hp, ?_⟩
  intro a
  letI : Fintype ((gameB v).State) := inferInstanceAs (Fintype (StateB A H J b))
  rw [Elaboration.outcomeMass, tsum_fintype]
  calc
    _ = (componentAction v σ mainMass a + componentAction v σ comMass a) /
        (1 + bigOmega A H J b) := by
      rw [componentAction, componentAction, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      change priorB (A := A) (H := H) (J := J) (b := b) t * _ = _
      rw [priorB_eq, div_mul_eq_mul_div, add_mul]
    _ = _ := by
      rw [mainOutcomeStatement_proved g H J b hI hJ v σ,
        onEvent_component v σ isMain mainMass (main_eq_ite hI), sum_main_total A H J b hJ,
        div_one, hc, add_div, one_div_mul_eq_div, div_mul_eq_mul_div]

end KM.PartB
