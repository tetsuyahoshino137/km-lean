import KM.PartB.ExpectedTargets
import KM.PartB.Grid

/-!
## Appendix A, the base-game functional and beliefs in the experiment

No commitment or equilibrium condition is used here. The calculation of
the conditional action law adapts the finite-fiber calculation of
`KM/PartA/Beliefs.lean` to an unshared last signal and the experimental
marginal (which differs from the marginal in the elaboration).
-/

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
variable {H J : ℕ}

theorem gLinearStatement_proved (g : BaseGame I A) : GLinearStatement g := by
  intro i a
  constructor
  · intro x y
    simp only [G, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro r x
    simp only [G, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem update_split (i : I) (a : A i) (c : ActionProfile I A) :
    Function.update c i a = (Equiv.piSplitAt i A).symm (a, fun j => c j) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hj]

theorem gProductStatement_proved (g : BaseGame I A) : GProductStatement g := by
  intro q hq i a
  let e := Equiv.piSplitAt i A
  let r := fun y : ∀ j : {j : I // j ≠ i}, A j =>
    (∏ j : {j : I // j ≠ i}, q j (y j)) * g i (e.symm (a, y))
  let f := fun z : A i × (∀ j : {j : I // j ≠ i}, A j) => q i z.1 * r z.2
  calc
    _ = ∑ c, f (e c) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [jointLaw, Fintype.prod_eq_mul_prod_subtype_ne (fun j => q j (c j)) i,
        update_split, mul_assoc]
      rfl
    _ = ∑ z, f z := e.sum_comp f
    _ = ∑ y, r y := by
      rw [Fintype.sum_prod_type]
      simp only [f, ← Finset.mul_sum, ← Finset.sum_mul, (hq i).2, one_mul]

theorem obs_given [NeZero J] (i : I) (w : SeqB A H J) (l : Fin (H+1)) :
    (∑ t, if t i = w then rawGiven (SigB A J) H (fun _ : I => SigB A J) l t else 0) =
      unitMass A H J := by
  refine Eq.trans ?_ ((typesStatement_proved A H J).1 l i w)
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = w <;> simp [ht]

theorem obs_mass [NeZero J] (i : I) (w : SeqB A H J) :
    obsMass i w = unitMass A H J := by
  refine Eq.trans ?_ ((typesStatement_proved A H J).2.2 i w)
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = w <;> simp [ht]

omit [Fintype I] in
theorem lengthPosteriorStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) : LengthPosteriorStatement A H J := by
  intro hJ i w l
  letI : NeZero J := ⟨hJ.ne'⟩
  have hp : 0 < unitMass A H J := by unfold unitMass; positivity
  rw [obs_given, obs_mass, div_right_comm, div_self hp.ne']

/-- At fixed length and own sequence, sum the uniform independent suffixes. -/
theorem slice_given_B [NeZero J] (σ : Policy A H J) (i : I) (w : SeqB A H J)
    (y : ∀ j : {j : I // j ≠ i}, A j) (l : Fin (H+1)) :
    (∑ t, if t i = w then rawGiven (SigB A J) H (fun _ : I => SigB A J) l t *
      oppPlayB σ i y t else 0) =
      (∑ t, if t i = w then rawGiven (SigB A J) H (fun _ : I => SigB A J) l t else 0) *
        ∏ j : {j : I // j ≠ i}, Q σ (pref w.1 (Nat.le_of_lt_succ l.isLt)) j (y j) := by
  rw [obs_given, unitMass]
  simp only [rawGiven, avg_times, paper_avg_ite, paper_avg_sum]
  rw [← avg_fiberWeight_mul w (Nat.le_of_lt_succ l.isLt)
    (fun s => ∏ j : {j : I // j ≠ i}, Q σ s j (y j))]
  apply congrArg avg
  funext r
  refine Eq.trans ?_ (slice_prod_sum (T := SeqTy A H J) (fun _ => fiberWeight r) i w
    (fun j t => σ j t (y j)))
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = w <;> simp only [ht, if_true, if_false]
  rfl

omit [Fintype I] in
theorem opponentBeliefStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) : OpponentBeliefStatement A H J := by
  intro hJ σ i w y
  letI : NeZero J := ⟨hJ.ne'⟩
  let p := fun l : Fin (H+1) =>
    (∑ t, if t i = w then rawGiven (SigB A J) H (fun _ : I => SigB A J) l t else 0) /
      ((H : ℝ) + 1) / obsMass i w
  let r := fun l : Fin (H+1) => ∏ j : {j : I // j ≠ i},
    Q σ (pref w.1 (Nat.le_of_lt_succ l.isLt)) j (y j)
  calc
    _ = ∑ l : Fin (H+1), p l * r l := by
      unfold experimentBelief
      simp only [rawPrior, avg_times, paper_avg_ite, paper_avg_sum, slice_given_B]
      rw [avg, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Finset.sum_div, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      unfold p r
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    _ = _ := by
      have hp (l) : p l = 1 / ((H : ℝ) + 1) := lengthPosteriorStatement_proved A H J hJ i w l
      simp only [hp, one_div_mul_eq_div, ← Finset.sum_div, avg, Fintype.card_fin, Nat.cast_add,
        Nat.cast_one, r]

/-- Sum over opponents' actions first, then use the product interpretation of G. -/
theorem experiment_base_payoff (E : Elaboration I A) (g : BaseGame I A)
    (hJ : 0 < J) (σ : Policy A H J) (i : I) (a : A i) (w : SeqB A H J) :
    (∑ t, if t i = w then rawPrior (SigB A J) H (fun _ : I => SigB A J) t *
      F E g (fun j => (σ j (t j)).mass) ⟨i,a⟩ else 0) / obsMass i w =
      avg fun l : Fin (H+1) =>
        G g i a (jointLaw (Q σ (pref w.1 (Nat.le_of_lt_succ l.isLt)))) := by
  letI : NeZero J := ⟨hJ.ne'⟩
  let p := rawPrior (SigB A J) H (fun _ : I => SigB A J)
  have hf (t : ∀ j, SeqTy A H J j) :
      (if t i = w then p t * F E g (fun j => (σ j (t j)).mass) ⟨i,a⟩ else 0) =
        ∑ y : E.OpponentAction i, (if t i = w then p t * oppPlayB σ i y t else 0) *
          g i (E.insertAction i a y) := by
    by_cases ht : t i = w
    · simp only [if_pos ht, F, Finset.mul_sum, mul_assoc]
      rfl
    · simp [ht]
  calc
    _ = ∑ y : E.OpponentAction i, experimentBelief σ i w y * g i (E.insertAction i a y) := by
      change (∑ t, if t i = w then p t * F E g (fun j => (σ j (t j)).mass) ⟨i,a⟩ else 0) /
        obsMass i w = _
      simp_rw [hf]
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_mul, mul_div_right_comm]
      rfl
    _ = _ := by
      simp only [opponentBeliefStatement_proved A H J hJ, avg_times, paper_avg_sum]
      apply congrArg avg
      funext l
      exact (gProductStatement_proved g _ (Q_prob σ _ (Nat.le_of_lt_succ l.isLt)) i a).symm

end KM.PartB
