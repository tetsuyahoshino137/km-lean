import KM.Nested.PriorSupport

/-! Assigned actions and the added part of the unnormalized payoff. -/
noncomputable section
open Classical
namespace KM.Nested

variable {I : Type} {A : I → Type} {N J : ℕ} [Fintype I] [∀ i, Fintype (A i)]
variable {b : ℝ} {g : BaseGame I A} (E : Experiment g b N J)

theorem commit_interim (σ : E.game.Strategy)
    (i : I) (l : Active A b N J i) (c : A i) (hl : l.val = .inr c) (a : A i) :
    E.game.interimPayoff σ i l a = if a = c then 1 else 0 := by
  let v : ℝ := if a = c then 1 else 0
  have state (t : E.game.State) (h : t i = l) : E.game.payoffAtState σ i a t = v := by
    have table (p : E.game.OpponentAction i) :
        E.game.payoff i (E.game.insertAction i a p) t = v := by
      change tablePay g b i (E.game.insertAction i a p) (t i).val = v
      rw [h, hl]
      simp [tablePay, Elaboration.insertAction, v]
    unfold Elaboration.payoffAtState
    simp_rw [table]
    rw [← Finset.sum_mul, ← Fintype.prod_sum]
    simp [DiscreteProb.finite_total]
  apply (div_eq_iff (E.pos i l).ne').mpr
  unfold typeMarginal DiscreteProb.eventMass
  rw [← tsum_mul_left]
  apply tsum_congr
  intro t
  by_cases ht : t i = l
  · simp only [Elaboration.interimNumerator, if_pos ht, state t ht, Set.mem_setOf_eq]
    exact mul_comm _ _
  · simp [Elaboration.interimNumerator, ht]

theorem commit : CommitStatement E := by
  intro σ hσ i l c hl
  have zero (a : A i) (ha : a ≠ c) : σ i l a = 0 := by
    by_contra hn
    have h := hσ i l a (lt_of_le_of_ne ((σ i l).nonneg a) (Ne.symm hn)) c
    rw [commit_interim E σ i l c hl c, commit_interim E σ i l c hl a] at h
    norm_num [ha] at h
  simpa only [Fintype.sum_eq_single c zero] using (σ i l).finite_total

theorem extend_commit (σ : E.game.Strategy) (hσ : E.game.IsBNE σ)
    (i : I) (c : A i) : E.extend σ i (.inr c) c = 1 := by
  by_cases h : 0 < rawMarg (A := A) (N := N) (J := J) b i (.inr c)
  · exact (E.extend_act σ i ⟨.inr c,h⟩ ▸ commit E σ hσ i ⟨.inr c,h⟩ c rfl)
  · simp [Experiment.extend, h]

theorem insert_update (i : I) (a : A i) (c : ∀ j, A j) :
    E.game.insertAction i a (fun j => c j.val) = Function.update c i a := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [Elaboration.insertAction]
  · simp [Elaboration.insertAction, hj]

/-- Opponents' product is a point mass because every factor gives its
assigned coordinate probability one. The claim also holds with zero weight
on a meeting, using the chosen extension of discarded labels. -/
theorem meeting_test (σ : E.game.Strategy) (hσ : E.game.IsBNE σ) (i : I)
    (w : Word A N J) (hw : Regular b w) (a : A i) (c : ∀ j, A j) :
    listTest E σ i w a (meeting i w c) = g i (Function.update c i a) := by
  let p : E.game.OpponentAction i := fun j => c j.val
  let q : DiscreteProb (E.game.OpponentAction i) :=
    independentAction {j : I // j ≠ i} (fun j => A j.val)
      (fun j => E.extend σ j.val (meeting i w c j.val))
  have hp : q p = 1 := by
    change ∏ j : {j : I // j ≠ i}, E.extend σ j.val (meeting i w c j.val) (c j.val) = 1
    apply Finset.prod_eq_one
    intro j _
    rw [meeting, if_neg j.property]
    exact extend_commit E σ hσ _ _
  have hz (r : E.game.OpponentAction i) (hr : r ≠ p) : q r = 0 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({r,p} : Finset _) ⊆ Finset.univ by simp) (fun x _ _ => q.nonneg x)
    rw [Finset.sum_pair hr, hp, q.finite_total] at hle
    exact le_antisymm (by linarith) (q.nonneg r)
  unfold listTest
  rw [if_pos (by simp [meeting])]
  change (∑ r, q r * tablePay g b i (E.game.insertAction i a r) (.inl w)) = _
  rw [Fintype.sum_eq_single p (fun r hr => mul_eq_zero_of_left (hz r hr) _), hp, one_mul]
  simp [tablePay, hw, p, insert_update]

theorem extra_pay : ExtraPayStatement E := by
  intro σ hσ i w a
  rw [extra_fiber b i w _ (fun t h => by simp [listTest,h])]
  by_cases hw : Regular b w
  · simp only [added, if_pos hw, meeting_test E σ hσ i w hw, V, Finset.mul_sum, mul_assoc]
  · simp [added, hw]

end KM.Nested
