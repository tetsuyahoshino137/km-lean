import KM.PartA.BeliefTargets

noncomputable section
open Classical
namespace KM.PartA

variable {I : Type} {A : I → Type} {H J k : ℕ} {Z : Type}

theorem pref_extend_eq (s : Word Z k) (z : Z) {l : ℕ} (hl : l ≤ k) :
    pref (extend s z) (hl.trans (Nat.le_succ k)) = pref s hl := by
  funext j
  exact Fin.snoc_castSucc (α := fun _ => Z) z s (Fin.castLE hl j)

theorem pref_extend_all (s : Word Z k) (z : Z) :
    pref (extend s z) (Nat.le_succ k) = s := pref_extend_eq s z le_rfl

theorem observed_extend (s : Word (Sig A J) H) (z : Sig A J) (i : I) :
    observed (extend s z) i = (s, fun b => z ⟨i,b⟩) := by
  unfold observed
  rw [pref_extend_all]
  simp [extend]

theorem observed_onto [NeZero J] (i : I) (u : Ty A H J i) :
    ∃ w : Word (Sig A J) (H+1), observed w i = u := by
  let z : Sig A J := fun d => if h : d.1 = i then u.2 (h ▸ d.2) else 0
  refine ⟨extend u.1 z, ?_⟩
  rw [observed_extend]
  simp [z]

variable [Fintype I] [∀ i, Fintype (A i)]
variable {g : BaseGame I A} {W : ℝ} (v : ValidData g W H J)
variable (σ : (gameA g W H J v).Strategy)

/-- Separate the shock known at the type from the expected base payoff. -/
theorem payoff_split (i : I) (b : A i) (u : Ty A H J i) :
    (gameA g W H J v).interimPayoff σ i u b =
      (∑ a, belief v σ i u a * g i ((gameA g W H J v).insertAction i b a)) +
        shock W i b u := by
  let E := gameA g W H J v
  letI : ∀ j, Fintype (E.Types j) := fun j => inferInstanceAs (Fintype (Ty A H J j))
  let p := rawPrior (Sig A J) H (Priv A J)
  have hp : 0 < E.marginal i u := v.positive i u
  have hm : (∑ t, if t i = u then p t else 0) = E.marginal i u := by
    unfold Elaboration.marginal typeMarginal DiscreteProb.eventMass
    rw [tsum_fintype]
    simp only [Set.mem_setOf_eq]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t i = u <;> simp only [ht, if_true, if_false]
    rfl
  have hi (a : E.OpponentAction i) : E.insertAction i b a i = b := by
    simp [Elaboration.insertAction]
  have hs (t : ∀ j, Ty A H J j) :
      E.interimNumerator σ i u b t =
        (∑ a : E.OpponentAction i,
          (if t i = u then p t * oppPlay σ i a t else 0) * g i (E.insertAction i b a)) +
        (if t i = u then p t else 0) * shock W i b u := by
    by_cases ht : t i = u
    · let q := independentAction {j : I // j ≠ i} (fun j => A j) (fun j => σ j (t j))
      have hq : (∑ a : E.OpponentAction i, oppPlay σ i a t) = 1 := q.finite_total
      have he (a : E.OpponentAction i) : E.payoff i (E.insertAction i b a) t =
          g i (E.insertAction i b a) + shock W i b u := by
        change g i _ + shock W i (E.insertAction i b a i) (t i) = _
        rw [hi, ht]
      unfold Elaboration.interimNumerator Elaboration.payoffAtState
      simp only [if_pos ht, he]
      change p t * (∑ a : E.OpponentAction i, oppPlay σ i a t *
        (g i (E.insertAction i b a) + shock W i b u)) = _
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq, one_mul,
        Finset.mul_sum, mul_assoc]
    · simp [Elaboration.interimNumerator, ht]
  change E.interimPayoff σ i u b = _
  unfold Elaboration.interimPayoff
  rw [tsum_fintype]
  change (∑ t : ∀ j, Ty A H J j, E.interimNumerator σ i u b t) / E.marginal i u = _
  simp_rw [hs]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hm, add_div, mul_div_cancel_left₀ _ hp.ne',
    Finset.sum_comm, Finset.sum_div]
  refine congrArg (· + shock W i b u) ?_
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul, mul_div_right_comm]
  rfl

theorem expected_of_belief (g : BaseGame I A) (W : ℝ) (H J : ℕ)
    (hb : BeliefStatement g W H J) : ExpectedPayoffStatement g W H J := by
  intro hJ v σ i b w
  rw [payoff_split]
  have hbase : (∑ a, belief v σ i (observed w i) a *
        g i ((gameA g W H J v).insertAction i b a)) =
      avg (fun l : Fin (H+1) =>
        F (gameA g W H J v) g (Q σ (pref w (Nat.le_of_lt l.isLt))) ⟨i,b⟩) := by
    simp only [hb hJ v σ i (observed w i), avg, div_mul_eq_mul_div, Finset.sum_mul,
      ← Finset.sum_div]
    rw [Finset.sum_comm]
    rfl
  rw [hbase]
  have hshock : shock W i b (observed w i) =
      avg (fun l : Fin (H+1) => grid W (w l ⟨i,b⟩)) := by
    rw [avg, Fin.sum_univ_castSucc, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    rfl
  rw [hshock]
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem cumulative_of_expected (g : BaseGame I A) (W : ℝ) (H J : ℕ)
    (he : ExpectedPayoffStatement g W H J) : CumulativeStatement g W H J := by
  intro hJ v σ
  refine ⟨fun s d => ?_, ?_, ?_⟩
  · simp [X]
  · intro k s hk z d
    unfold X
    rw [Fin.sum_univ_castSucc, add_assoc]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro l _
      have hp := pref_extend_eq s z (Nat.le_of_lt l.isLt)
      have ht : extend s z l.castSucc = s l := Fin.snoc_castSucc (α := fun _ => Sig A J) z s l
      rw [ht, hp]
    · rw [pref_extend_all]
      simp [extend]
  · intro w i b
    rw [he hJ v σ i b w, avg, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
      mul_div_cancel₀ _ (by positivity : (H : ℝ)+1 ≠ 0)]
    rfl

theorem bne_of_cumulative (g : BaseGame I A) (W : ℝ) (H J : ℕ)
    (hc : CumulativeStatement g W H J) : BneStatement g W H J := by
  intro hJ v σ
  letI : NeZero J := ⟨hJ.ne'⟩
  have hn : (0 : ℝ) < H+1 := by positivity
  simp only [(hc hJ v σ).2.2, mul_le_mul_iff_right₀ hn]
  constructor
  · exact fun h i w b hb c => h i (observed w i) b hb c
  · intro h i u
    obtain ⟨w,rfl⟩ := observed_onto i u
    exact h i w

end KM.PartA
