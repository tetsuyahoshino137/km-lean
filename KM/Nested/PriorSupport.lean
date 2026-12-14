import KM.Nested.PriorTargets
import KM.Nested.Averages

/-!
# Restricting the raw distribution

Every positive mass state survives. Restricting sums along the coordinatewise
injection therefore preserves every expectation, including the tests used
later to compute marginal probabilities and incentives.
-/

noncomputable section
open Classical
namespace KM.Nested

variable {I : Type} {A : I → Type} {N J : ℕ} [Fintype I] [∀ i, Fintype (A i)]
variable {b : ℝ} {g : BaseGame I A}

theorem added_nonneg (b : ℝ) (i : I) (w : Word A N J) (c : ∀ j, A j) :
    0 ≤ added b i w c := by
  unfold added
  split
  · next h => exact mul_nonneg (by unfold z; positivity) (h c).1
  · exact le_rfl

theorem R_nonneg (A : I → Type) [∀ i, Fintype (A i)] (b : ℝ) (N J : ℕ) :
    0 ≤ R A b N J :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun c _ => added_nonneg b i w c

theorem normalizer_pos (A : I → Type) [∀ i, Fintype (A i)] (b : ℝ) (N J : ℕ) :
    0 < 1 + R A b N J := add_pos_of_pos_of_nonneg one_pos (R_nonneg A b N J)

theorem list_denominator_pos (b : ℝ) (w : Word A N J) :
    0 < 1 + if Regular b w then Lambda b w else 0 := by
  apply add_pos_of_pos_of_nonneg one_pos
  split
  · next h => exact Finset.sum_nonneg fun c _ => (h c).1
  · exact le_rfl

theorem list_weight_pos (A : I → Type) [∀ i, Fintype (A i)] (N J : ℕ) [NeZero J] :
    0 < z A N J := by
  unfold z
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem rawMass_nonneg (b : ℝ) (t : RawState A N J) : 0 ≤ rawMass b t := by
  unfold rawMass extra
  apply add_nonneg
  · apply draw_nonneg
    intro x
    split <;> norm_num
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun w _ =>
      Finset.sum_nonneg fun c _ => mul_nonneg (added_nonneg b i w c) ?_
    dsimp only; split <;> norm_num

theorem preserved_state (t : RawState A N J) (ht : 0 < rawMass b t) :
    ∃ s : ActiveState A b N J, unpack s = t := by
  have alive (i : I) : 0 < rawMarg b i (t i) := by
    unfold rawMarg
    apply Finset.sum_pos'
    · intro y _
      apply mul_nonneg (rawMass_nonneg b y)
      split <;> norm_num
    · exact ⟨t, Finset.mem_univ _, by simpa using ht⟩
  exact ⟨fun i => ⟨t i, alive i⟩, rfl⟩

section
variable (A N J b)

theorem removal :
    RemovalStatement A N J b := by
  intro f
  refine Fintype.sum_of_injective unpack ?_ _ _ ?_ (fun _ => rfl)
  · intro x y h
    exact funext fun i => Subtype.ext (congrFun h i)
  · intro t ht
    have hz : rawMass b t = 0 :=
      le_antisymm (le_of_not_gt fun h => ht (preserved_state t h)) (rawMass_nonneg b t)
    exact mul_eq_zero_of_left hz _

end

theorem restricted_marginal (p : DiscreteProb (ActiveState A b N J))
    (hp : ∀ t, p t = rawMass b (unpack t) / (1 + R A b N J))
    (i : I) (l : Active A b N J i) :
    typeMarginal I p i l = rawMarg b i l.val / (1 + R A b N J) := by
  unfold typeMarginal DiscreteProb.eventMass rawMarg
  rw [tsum_fintype, ← removal A N J b (fun t => if t i = l.val then 1 else 0),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t i = l
  · simp [h, hp, unpack]
  · have hn : (t i).val ≠ l.val := fun he => h (Subtype.ext he)
    simp [h, hn, unpack]

/-- If the list belongs to the given player, no other player's added
meeting can lie on this fiber. Coincident states are still summed over c. -/
theorem extra_fiber (b : ℝ) (i : I) (w : Word A N J) (f : RawState A N J → ℝ)
    (hf : ∀ t, t i ≠ .inl w → f t = 0) :
    extra b f = ∑ c, added b i w c * f (meeting i w c) := by
  unfold extra
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single w]
  · intro u hu
    exact Finset.sum_eq_zero fun c _ =>
      mul_eq_zero_of_right _ (hf _ (by simp [meeting, hu]))
  · intro j hj
    exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun c _ =>
      mul_eq_zero_of_right _ (hf _ (by simp [meeting, Ne.symm hj]))

theorem extra_sum {D : Type} [Fintype D] (b : ℝ) (f : D → RawState A N J → ℝ) :
    extra b (fun y => ∑ d, f d y) = ∑ d, extra b (f d) := by
  unfold extra
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := D))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := D))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]

theorem extra_mul_const (b : ℝ) (f : RawState A N J → ℝ) (a : ℝ) :
    extra b (fun t => f t * a) = extra b f * a := by
  simp only [extra, Finset.sum_mul, mul_assoc]

section
variable (A N J b)

theorem rawMass_eq :
    RawMassStatement A N J b := by
  intro f
  simp only [rawMass, add_mul, Finset.sum_add_distrib, ← draw_mul_const, ← extra_mul_const]
  congr 1
  · rw [← draw_sum (fun t x => (if allLists x = t then 1 else 0) * f t)]
    simp [ite_mul]
  · rw [← extra_sum b (fun t x => (if x = t then 1 else 0) * f t)]
    simp [ite_mul]

end

variable (E : Experiment g b N J)

theorem transfer : TransferStatement E := by
  intro f
  simp only [E.canon, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [removal A N J b f, rawMass_eq A N J b f]

theorem normal : NormalStatement E := by
  intro i w hw t ht _ a
  change tablePay g b i a (t i).val = g i a
  rw [ht]
  simp [Experiment.list, tablePay, hw]

theorem Experiment.extend_act (σ : E.game.Strategy) (i : I) (l : Active A b N J i) :
    E.extend σ i l.val = σ i l := by
  rcases l with ⟨w | c, hl⟩
  · rfl
  · simp [extend, hl]

theorem Experiment.extend_list (σ : E.game.Strategy) (i : I) (w : Word A N J) :
    E.extend σ i (.inl w) = E.lists σ i w := rfl

end KM.Nested
