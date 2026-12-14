import KM.Nested.Forecast

/-!
# Finite conditional laws of the list draw

We exchange unused entries bijectively for the marginal calculation.
For incentives, split out the observed player's coordinate before
multiplying opponents' conditional probabilities. All identities use
test functions on finite spaces, including the indicators of singletons.
-/

noncomputable section
namespace KM.Nested
open Classical

variable {I : Type} {A : I → Type} {N J : ℕ}
variable [Fintype I] [∀ i, Fintype (A i)]

theorem drawK_marginal [NeZero J] : MarginalKStatement A N J := by
  intro k i f
  let swap : Word A N J × Word A N J → Word A N J × Word A N J :=
    fun p => (splice k.val p.1 p.2, splice k.val p.2 p.1)
  have hs : Function.Involutive swap := by
    rintro ⟨s,w⟩
    apply Prod.ext <;> funext j <;> by_cases h : j.val < k.val <;> simp [swap, splice, h]
  have he := avg_equiv (Function.Involutive.toPerm swap hs) (fun p => f p.1)
  rw [avg_pair, avg_pair (fun p : Word A N J × Word A N J => f p.1)] at he
  change avg (fun s : Word A N J => avg (fun w => f (splice k.val s w))) =
    avg (fun s => avg (fun _ : Word A N J => f s)) at he
  have step (s : Word A N J) :
      avg (fun w : I → Word A N J => f (splice k.val s (w i))) =
      avg (fun t => f (splice k.val s t)) := avg_eval i (fun t => f (splice k.val s t))
  simp only [avg_const] at he
  simpa only [drawK, step] using he

theorem draw_marginal [NeZero N] [NeZero J] : MarginalStatement A N J := by
  intro i f
  change avg (fun k : Fin N => drawK k (fun x => f (x i))) = avg f
  simp only [fun k => drawK_marginal k i f, avg_const]

theorem draw_weight [NeZero N] [NeZero J] : WeightStatement A N J := by
  intro i w
  rw [draw_marginal i (fun t => if t = w then 1 else 0)]
  simp [avg, z]

/-- Bayes' ratio for the common prefix length on the original list draw. -/
theorem drawK_posterior [NeZero N] [NeZero J] (k : Fin N) (i : I) (w : Word A N J) :
    (drawK k (fun x => if x i = w then 1 else 0) / N) /
      draw (fun x => if x i = w then 1 else 0) = 1 / (N : ℝ) := by
  rw [draw_weight i w, drawK_marginal k i (fun t => if t = w then 1 else 0)]
  have hc : (Fintype.card (Word A N J) : ℝ) ≠ 0 := by positivity
  simp only [avg, z, Fintype.sum_ite_eq']
  field_simp

/-- At fixed K and s fresh lists are independent. -/
theorem avg_prod_coords {D B : Type} [Fintype D] [DecidableEq D] [Fintype B]
    (f : D → B → ℝ) :
    avg (fun w : D → B => ∏ i, f i (w i)) = ∏ i, avg (f i) := by
  simp only [avg, ← Fintype.prod_sum f, Finset.prod_div_distrib,
    Fintype.card_fun, Finset.prod_const, Finset.card_univ, Nat.cast_pow]

theorem draw_product : ProductStatement A N J := by
  intro σ k s a
  exact avg_prod_coords (fun i t => σ i (splice k s t) (a i))

theorem nu_eq [NeZero J] : NuStatement A N J := by
  intro σ a
  simp only [nu, draw, fun k s => draw_product σ k s a]

theorem nu_prefix [NeZero J] : PrefixLawStatement A N J := by
  intro σ a
  rw [nu_eq σ a]
  apply congrArg avg
  funext k
  let e := splitWord A N J k.val k.isLt.le
  have he := avg_equiv e.symm (fun s => P σ k.val s a)
  rw [← he, avg_pair]
  have h (s : Fin k.val → Card A J) (t : Fin (N-k.val) → Card A J) :
      P σ k.val (e.symm (s,t)) = P σ k.val (pad N s) := by
    apply P_congr_prefix
    intro l hl
    simp [e, splitWord, pad, hl, show l < k from hl]
  simp only [h, avg_const]


/-- Integrate out the focal player's action. This identity holds for
any function of the entire tuple of opponents' actions. -/
theorem opp_marginal [NeZero J] (σ : Policy A N J) (k : ℕ) (s : Word A N J)
    (i : I) (f : Opp A i → ℝ) :
    (∑ c, P σ k s c * f (fun j => c j.val)) =
      ∑ a : Opp A i, (∏ j, Q σ k s j.val (a j)) * f a := by
  let e := Equiv.piSplitAt i A
  let m : A i × Opp A i → ℝ := fun p =>
    Q σ k s i p.1 * ((∏ j, Q σ k s j.val (p.2 j)) * f p.2)
  calc
    _ = ∑ c, m (e c) := by
      apply Finset.sum_congr rfl
      intro c _
      change (∏ j, Q σ k s j (c j)) * f (fun j => c j.val) =
        Q σ k s i (c i) * ((∏ j : {j : I // j ≠ i}, Q σ k s j.val (c j.val)) * f _)
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => Q σ k s j (c j)) i, mul_assoc]
      rfl
    _ = ∑ p, m p := e.sum_comp m
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [m, ← Finset.mul_sum, ← Finset.sum_mul, (Q_prob σ k s i).2, one_mul]

/-- Given the shared word, the test for the observed player's list
factors out of the independent completion averages for the opponents. -/
theorem opp_fixed [NeZero J] (k : ℕ) (s : Word A N J) (σ : Policy A N J)
    (i : I) (w : Word A N J) (f : Opp A i → ℝ) :
    avg (fun x : I → Word A N J => oppTest σ i w f (fun j => splice k s (x j))) =
    avg (fun x : I → Word A N J => if splice k s (x i) = w then
      ∑ c, P σ k s c * f (fun j => c j.val) else 0) := by
  let e := Equiv.piSplitAt i (fun _ => Word A N J)
  let T := {j : I // j ≠ i} → Word A N J
  let m : T → ℝ := fun x => ∑ a : Opp A i,
    (∏ j, σ j.val (splice k s (x j)) (a j)) * f a
  have hm : avg m = ∑ c, P σ k s c * f (fun j => c j.val) := by
    rw [opp_marginal σ k s i f]
    unfold m
    rw [avg_sum (fun (a : Opp A i) (x : T) =>
      (∏ j, σ j.val (splice k s (x j)) (a j)) * f a)]
    apply Finset.sum_congr rfl
    intro a _
    rw [avg_mul_const]
    exact congrArg (fun r => r * f a) (avg_prod_coords
      (fun (j : {j : I // j ≠ i}) t => σ j.val (splice k s t) (a j)))
  let F : Word A N J × T → ℝ := fun p => if splice k s p.1 = w then m p.2 else 0
  change avg (fun x => F (e x)) = _
  rw [avg_equiv e F, avg_pair,
    avg_eval i (fun t => if splice k s t = w then ∑ c, P σ k s c * f (fun j => c j.val) else 0)]
  apply congrArg avg
  funext t
  by_cases ht : splice k s t = w
  · simpa only [F, if_pos ht] using hm
  · simp only [F, if_neg ht, avg_const]

/-- At fixed K the event specifying the whole list fixes its prefix;
the remaining weight of the event is exactly z. -/
theorem drawK_opponents [NeZero J] : OpponentsKStatement A N J := by
  intro k σ i w f
  let L := ∑ c, P σ k.val w c * f (fun j => c j.val)
  let test : Word A N J → ℝ := fun u => if u = w then L else 0
  have h (s : Word A N J) (x : I → Word A N J) :
      (if splice k.val s (x i) = w then ∑ c, P σ k.val s c * f (fun j => c j.val) else 0) =
      test (splice k.val s (x i)) := by
    by_cases hw : splice k.val s (x i) = w
    · have hp : P σ k.val s = P σ k.val w := by
        apply P_congr_prefix
        intro l hl
        rw [← hw]
        exact (if_pos hl).symm
      simp only [test, L, if_pos hw, hp]
    · simp only [test, if_neg hw]
  calc
    _ = drawK k (fun x => test (x i)) := by
      unfold drawK
      apply congrArg avg
      funext s
      rw [opp_fixed k.val s σ i w f]
      simp only [h]
    _ = avg test := drawK_marginal k i test
    _ = _ := by
      change avg test = z A N J * L
      simp only [avg, test, Fintype.sum_ite_eq', z, div_eq_inv_mul]

theorem draw_opponents [NeZero J] : OpponentsStatement A N J := by
  intro σ i w f
  change avg (fun k : Fin N => drawK k (oppTest σ i w f)) = _
  simp only [fun k => drawK_opponents k σ i w f, avg_const_mul]

end KM.Nested
