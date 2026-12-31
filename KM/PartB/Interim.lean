import KM.PartB.Beliefs

/-! ## The interim payoff in the retained type space

The model's summation uses the prior on all states. We keep the prior
and marginal of that model, and separate the base-game payoff from the
constant known to the owner of a sequence. For commitments the entire
payoff is constant conditional on the player's own type and action.
-/

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
variable {H J : ℕ} {b : ℝ} {g : BaseGame I A}
variable (v : ValidData g H J b) (σ : (gameB v).Strategy)

theorem marginal_sum_B (i : I) (u : TyB A H J b i) :
    (∑ t : StateB A H J b, if t i = u then priorB t else 0) = (gameB v).marginal i u := by
  letI : ∀ j, Fintype ((gameB v).Types j) := fun j => inferInstanceAs (Fintype (TyB A H J b j))
  unfold Elaboration.marginal typeMarginal DiscreteProb.eventMass
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = u <;> simp only [Set.mem_setOf_eq, ht, if_true, if_false]
  rfl

theorem interim_sum_B (i : I) (u : TyB A H J b i) (a : A i) :
    (gameB v).interimPayoff σ i u a =
      (∑ t : StateB A H J b, if t i = u then priorB t * (gameB v).payoffAtState σ i a t
        else 0) / (gameB v).marginal i u := by
  letI : ∀ j, Fintype ((gameB v).Types j) := fun j => inferInstanceAs (Fintype (TyB A H J b j))
  rw [Elaboration.interimPayoff, tsum_fintype]
  refine congrArg (· / (gameB v).marginal i u) ?_
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = u <;> simp only [Elaboration.interimNumerator, ht, if_true, if_false]
  rfl

theorem payoff_at_sequence (i : I) (a : A i) (w : SeqB A H J)
    (t : StateB A H J b) (ht : t i = .inl w) :
    (gameB v).payoffAtState σ i a t =
      F (gameB v) g (fun j => (σ j (t j)).mass) ⟨i,a⟩ +
        (if typical b w then 0 else G g i a (mean b w)) := by
  let E := gameB v
  have he (y : E.OpponentAction i) : E.payoff i (E.insertAction i a y) t =
      g i (E.insertAction i a y) + (if typical b w then 0 else G g i a (mean b w)) := by
    change payoffB g i (E.insertAction i a y) t = _
    have hi : E.insertAction i a y i = a := by simp [Elaboration.insertAction]
    by_cases h : typical b w <;> simp [payoffB, ht, h, hi]
  let q := independentAction {j : I // j ≠ i} (fun j => A j) (fun j => σ j (t j))
  change (∑ y : E.OpponentAction i, q y * E.payoff i (E.insertAction i a y) t) = _
  simp only [he, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, q.finite_total, one_mul]
  rfl

/-- Separation at the type, in the style of KM.PartA.payoff_split. -/
theorem interim_sequence (i : I) (a : A i) (w : SeqB A H J) :
    (gameB v).interimPayoff σ i (.inl w) a =
      (∑ t : StateB A H J b, if t i = .inl w then priorB t *
         F (gameB v) g (fun j => (σ j (t j)).mass) ⟨i,a⟩ else 0) /
        (gameB v).marginal i (.inl w) + (if typical b w then 0 else G g i a (mean b w)) := by
  let R := if typical b w then 0 else G g i a (mean b w)
  have split (t : StateB A H J b) :
      (if t i = .inl w then priorB t * (gameB v).payoffAtState σ i a t else 0) =
        (if t i = .inl w then priorB t *
         F (gameB v) g (fun j => (σ j (t j)).mass) ⟨i,a⟩ else 0) +
          (if t i = .inl w then priorB t else 0) * R := by
    by_cases ht : t i = .inl w
    · rw [if_pos ht, if_pos ht, if_pos ht, payoff_at_sequence v σ i a w t ht, mul_add]
    · simp [ht]
  have hp : 0 < (gameB v).marginal i (.inl w) := (gameB v).positive_marginal i (.inl w)
  rw [interim_sum_B]
  simp_rw [split]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, marginal_sum_B v, add_div,
    mul_div_cancel_left₀ _ hp.ne']

theorem interim_commitment (i : I) (x : {a : A i // 0 < rawMarg A H J b i (.inr a)}) (a : A i) :
    (gameB v).interimPayoff σ i (.inr x) a = if a = x.val then 1 else 0 := by
  let E := gameB v
  let R : ℝ := if a = x.val then 1 else 0
  have hs (t : StateB A H J b) (ht : t i = .inr x) : E.payoffAtState σ i a t = R := by
    have he (y : E.OpponentAction i) : E.payoff i (E.insertAction i a y) t = R := by
      change payoffB g i (E.insertAction i a y) t = _
      have hi : E.insertAction i a y i = a := by simp [Elaboration.insertAction]
      simp only [payoffB, ht, hi, R]
    let q := independentAction {j : I // j ≠ i} (fun j => A j) (fun j => σ j (t j))
    change (∑ y : E.OpponentAction i, q y * E.payoff i (E.insertAction i a y) t) = _
    simp only [he, ← Finset.sum_mul, q.finite_total, one_mul]
  have h (t : StateB A H J b) :
      (if t i = .inr x then priorB t * (gameB v).payoffAtState σ i a t else 0) =
        (if t i = .inr x then priorB t else 0) * R := by
    by_cases ht : t i = .inr x
    · rw [if_pos ht, if_pos ht, hs t ht]
    · simp [ht]
  rw [interim_sum_B]
  simp_rw [h]
  have hp : 0 < (gameB v).marginal i (.inr x) := (gameB v).positive_marginal i (.inr x)
  rw [← Finset.sum_mul, marginal_sum_B v, mul_div_cancel_left₀ _ hp.ne']

theorem isBNE_committed (h : (gameB v).IsBNE σ) : Committed v σ := by
  intro i x
  apply point_mass
  intro a ha
  by_contra hn
  have hm := h i (.inr x) a (lt_of_le_of_ne ((σ i (.inr x)).nonneg a) (Ne.symm hn)) x.val
  rw [interim_commitment, interim_commitment, if_pos rfl, if_neg ha] at hm
  exact one_pos.not_ge hm

theorem committed_optimal (hc : Committed v σ)
    (i : I) (x : {a : A i // 0 < rawMarg A H J b i (.inr a)}) (a : A i)
    (ha : 0 < σ i (.inr x) a) (d : A i) :
    (gameB v).interimPayoff σ i (.inr x) d ≤ (gameB v).interimPayoff σ i (.inr x) a := by
  have h : a = x.val := by
    by_contra hn
    exact ha.ne' (exclusive _ _ (hc i x) a hn)
  rw [interim_commitment, interim_commitment, if_pos h]
  split <;> norm_num

/-- The retained commitment types at a profile generated by c play the indicated actions. -/
theorem committed_base_value (hc : Committed v σ) (i : I) (a : A i) (w : SeqB A H J)
    (t : StateB A H J b) (c : ActionProfile I A) (ht : castRaw t = comProfile i w c) :
    F (gameB v) g (fun j => (σ j (t j)).mass) ⟨i,a⟩ = g i (Function.update c i a) := by
  let E := gameB v
  let y : E.OpponentAction i := fun j => c j
  let q := independentAction {j : I // j ≠ i} (fun j => A j) (fun j => σ j (t j))
  have hp : q y = 1 := by
    apply Finset.prod_eq_one
    intro j _
    have hj := congrFun ht j.val
    simp only [castRaw, comProfile, if_neg j.property] at hj
    change σ j (t j) (c j) = 1
    cases h : t j with
    | inl w' => simp [h, rawOf] at hj
    | inr x =>
      have hx : x.val = c j := by simpa [h, rawOf] using hj
      rw [← hx]
      exact hc j x
  change (∑ z : E.OpponentAction i, q z * g i (E.insertAction i a z)) = _
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _), hp, one_mul, update_split]
  · rfl
  · intro z _ hz
    rw [exclusive q y hp z hz, zero_mul]

/-- Linearity applies even when the average has negative coordinates. -/
theorem G_mean (g : BaseGame I A) (b : ℝ) (i : I) (a : A i) (w : SeqB A H J) :
    G g i a (mean b w) =
      avg fun l : Fin (H+1) => G g i a (fun c => gridB I b (extend w.1 w.2 l c)) := by
  let z := fun l : Fin (H+1) => fun c => gridB I b (extend w.1 w.2 l c)
  have hmean : mean b w = (1 / ((H : ℝ) + 1)) • ∑ l, z l := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_castSucc, one_div_mul_eq_div]
    simp [mean, z, extend]
  let L := IsLinearMap.mk' _ (gLinearStatement_proved g i a)
  change L (mean b w) = avg fun l => L (z l)
  rw [hmean, map_smul, map_sum, smul_eq_mul, one_div_mul_eq_div,
    avg, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

theorem G_terminal (g : BaseGame I A) (b : ℝ) (u : Policy A H J) (i : I) (a : A i)
    (w : SeqB A H J) :
    G g i a (X b u (extend w.1 w.2)) =
      ∑ l : Fin (H+1), G g i a (jointLaw (Q u (pref w.1 (Nat.le_of_lt_succ l.isLt))) +
        fun c => gridB I b (extend w.1 w.2 l c)) := by
  let f := fun l : Fin (H+1) => jointLaw (Q u (pref w.1 (Nat.le_of_lt_succ l.isLt))) +
    fun c => gridB I b (extend w.1 w.2 l c)
  have hX : X b u (extend w.1 w.2) = ∑ l, f l := by
    funext c
    rw [X, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [pref_extend_eq w.1 w.2 (Nat.le_of_lt_succ l.isLt)]
    rfl
  rw [hX]
  exact map_sum (IsLinearMap.mk' _ (gLinearStatement_proved g i a)) f Finset.univ

end KM.PartB
