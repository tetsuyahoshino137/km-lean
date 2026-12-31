import KM.PartA.ExperimentTargets

/-! The finite experiment and its type laws. -/
noncomputable section
open Classical
namespace KM.PartA

variable {I Z U : Type} {H k : ℕ}

theorem paper_avg_const (Y : Type) [Fintype Y] [Nonempty Y] (x : ℝ) :
    avg (fun _ : Y => x) = x := by
  have h : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ x h

theorem paper_avg_sum {B C : Type} [Fintype B] [Fintype C] (f : B → C → ℝ) :
    (∑ b, avg (f b)) = avg (fun c => ∑ b, f b c) := by
  unfold avg
  rw [← Finset.sum_div, Finset.sum_comm]

theorem paper_avg_ite (Y : Type) [Fintype Y] (p : Prop) [Decidable p] (f : Y → ℝ) :
    (if p then avg f else 0) = avg (fun y => if p then f y else 0) := by
  by_cases hp : p <;> simp [avg, hp]

theorem paper_avg_prob {B C : Type} [Fintype B] [Nonempty B] [Fintype C]
    (p : B → C → ℝ) (hp : ∀ b, IsProbability (p b)) :
    IsProbability (fun c => avg (fun b => p b c)) := by
  constructor
  · intro c
    exact div_nonneg (Finset.sum_nonneg fun b _ => (hp b).1 c) (by positivity)
  · rw [paper_avg_sum (fun c b => p b c)]
    simp only [fun b => (hp b).2, paper_avg_const]

/-- Split the product at the observed coordinate. Other coordinates may be
tested by arbitrary factors, e.g. their conditional mixed-action weights. -/
theorem slice_prod_sum [Fintype I] {T : I → Type} [∀ i, Fintype (T i)]
    (p : ∀ i, T i → ℝ) (i : I) (u : T i)
    (f : ∀ j : {j : I // j ≠ i}, T j → ℝ) :
    (∑ t : ∀ j, T j, if t i = u then
      (∏ j, p j (t j)) * ∏ j : {j : I // j ≠ i}, f j (t j) else 0) =
      p i u * ∏ j : {j : I // j ≠ i}, ∑ v : T j, p j v * f j v := by
  let e := Equiv.piSplitAt i T
  let test : T i × (∀ j : {j : I // j ≠ i}, T j) → ℝ :=
    fun z => if z.1 = u then p i z.1 * ∏ j, p j.val (z.2 j) * f j (z.2 j) else 0
  calc
    _ = ∑ t : ∀ j, T j, test (e t) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => p j (t j)) i, mul_assoc,
        ← Finset.prod_mul_distrib]
      rfl
    _ = ∑ z, test z := e.sum_comp test
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [test, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Fintype.sum_ite_eq', ← Finset.mul_sum]
      rw [Fintype.prod_sum]

theorem marg_jointLaw [Fintype I] {T : I → Type} [∀ i, Fintype (T i)]
    (p : ∀ i, T i → ℝ) (hp : ∀ j, IsProbability (p j)) (i : I) :
    marg (jointLaw p) i = p i := by
  funext u
  simpa only [marg, jointLaw, Finset.prod_const_one, mul_one, fun j => (hp j).2]
    using slice_prod_sum p i u (fun _ _ => 1)

variable [Fintype Z] [Fintype U]

/-- Given the common word, the remaining word and the private entry of a player's type are
independent and uniformly distributed. -/
theorem fiberWeight_prob [Nonempty Z] [Nonempty U] (s : Word Z k) (hk : k ≤ H) :
    IsProbability (fiberWeight s : Word Z H × U → ℝ) := by
  constructor
  · intro t
    unfold fiberWeight
    split_ifs <;> positivity
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    have hcard : (Fintype.card (Word Z m × U) : ℝ) ≠ 0 := by positivity
    have hpre (r : Word Z k) (w : Word Z m) : pref (Fin.appendEquiv k m (r,w)) hk = r := by
      funext i
      exact Fin.append_left r w i
    rw [Fintype.sum_prod_type, ← (Fin.appendEquiv (α := Z) k m).sum_comp,
      Fintype.sum_prod_type]
    simp only [fiberWeight, dif_pos hk, hpre,
      Nat.add_sub_cancel_left, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
    simp only [Fintype.card_prod, Nat.cast_mul] at hcard ⊢
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    exact mul_one_div_cancel hcard

theorem avg_fiberWeight_mul (u : Word Z H × U) (hk : k ≤ H) (f : Word Z k → ℝ) :
    avg (fun r : Word Z k => fiberWeight r u * f r) =
      1 / (Fintype.card (Word Z H × U) : ℝ) * f (pref u.1 hk) := by
  have hcard : Fintype.card (Word Z H × U) =
      Fintype.card (Word Z k) * Fintype.card (Word Z (H-k) × U) := by
    simp only [Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_assoc,
      ← pow_add, Nat.add_sub_of_le hk]
  simp only [avg, fiberWeight, dif_pos hk, ite_mul, zero_mul, Fintype.sum_ite_eq,
    hcard, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem avg_fiberWeight (u : Word Z H × U) (hk : k ≤ H) :
    avg (fun r : Word Z k => fiberWeight r u) =
      1 / (Fintype.card (Word Z H × U) : ℝ) := by
  simpa using avg_fiberWeight_mul u hk (fun _ => 1)

variable {V : I → Type} [∀ i, Fintype (V i)] {A : I → Type}

theorem Q_last (σ : ∀ i, Obs Z H V i → DiscreteProb (A i))
    (s : Word Z H) (i : I) (a : A i) :
    Q σ s i a = avg fun b : V i => σ i (s,b) a := by
  have hpre (t : Word Z H) : pref t (le_refl H) = t := rfl
  rw [Q, Fintype.sum_prod_type]
  simp only [fiberWeight, dif_pos (le_refl H), hpre, Nat.sub_self, Fintype.card_prod,
    show Fintype.card (Word Z 0) = 1 by simp [Word], one_mul, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq',
    ← Finset.sum_div, one_div_mul_eq_div, avg]


variable [Fintype I]

/-- Every length has a normalized product kernel and uniform weight. -/
theorem experimentStatement_proved (Z : Type) [Fintype Z] [Nonempty Z] (H : ℕ)
    (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] :
    experimentStatement Z H V := by
  have hg (l : Fin (H+1)) : IsProbability (rawGiven Z H V l) := by
    exact paper_avg_prob
      (fun r : Word Z l.val => jointLaw (fun i => (fiberWeight r : Obs Z H V i → ℝ)))
      (fun r => jointLaw_isProbability (fun i => fiberWeight_prob r (Nat.le_of_lt_succ l.isLt)))
  have hd (l : Fin (H+1)) (t : ∀ i, Obs Z H V i) :
      (∑ r : Word Z l.val, drawMass l r t) = rawGiven Z H V l t / (H+1 : ℕ) := by
    simp only [drawMass, ← Finset.sum_div, Fintype.card_fin, rawGiven, avg]
  have hl (l : Fin (H+1)) : lengthMass Z H V l = (1 : ℝ) / (H+1 : ℕ) := by
    simp only [lengthMass, hd, ← Finset.sum_div, (hg l).2]
  refine ⟨paper_avg_prob (rawGiven Z H V) hg, ?_, hg, hl, ?_⟩
  · intro t
    simp only [hd, ← Finset.sum_div, rawPrior, avg, Fintype.card_fin]
  · intro l t
    rw [hl, hd]
    field_simp

theorem marg_avg {B : Type} [Fintype B] {T : I → Type} [∀ i, Fintype (T i)]
    (p : B → (∀ i, T i) → ℝ) (i : I) (u : T i) :
    marg (fun t => avg (fun b => p b t)) i u = avg (fun b => marg (p b) i u) := by
  unfold marg
  simp only [paper_avg_ite, paper_avg_sum]

theorem sum_ite_marg {T : I → Type} [∀ i, Fintype (T i)] (p : (∀ j, T j) → ℝ)
    (i : I) (u : T i) [DecidableEq (T i)] :
    (∑ t : ∀ j, T j, if t i = u then p t else 0) = marg p i u := by
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = u <;> simp [ht]

theorem conditionalTypesStatement_proved (Z : Type) [Fintype Z] [Nonempty Z] (H : ℕ)
    (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] :
    conditionalTypesStatement Z H V := by
  have hu (l : Fin (H+1)) (i : I) (u : Obs Z H V i) :
      marg (rawGiven Z H V l) i u = (1 : ℝ) / Fintype.card (Obs Z H V i) := by
    let p := fun r : Word Z l.val => fun i => (fiberWeight r : Obs Z H V i → ℝ)
    have hp (r : Word Z l.val) (i : I) : IsProbability (p r i) :=
      fiberWeight_prob r (Nat.le_of_lt_succ l.isLt)
    rw [show rawGiven Z H V l = (fun t => avg (fun r => jointLaw (p r) t)) from rfl,
      marg_avg (fun r => jointLaw (p r))]
    simp only [fun r => marg_jointLaw (p r) (hp r) i]
    exact avg_fiberWeight u (Nat.le_of_lt_succ l.isLt)
  refine ⟨?_, ?_, ?_⟩
  · intro l i u
    exact (sum_ite_marg _ i u).trans (hu l i u)
  · intro l r t
    rw [(experimentStatement_proved Z H V).2.2.2.1 l]
    simp only [drawMass, Fintype.card_fin, fiberWeight, dif_pos (Nat.le_of_lt_succ l.isLt)]
    field_simp
  · intro i u
    have h : marg (rawPrior Z H V) i u = (1 : ℝ) / Fintype.card (Obs Z H V i) := by
      unfold rawPrior
      rw [marg_avg (rawGiven Z H V)]
      simp only [hu, paper_avg_const]
    exact (sum_ite_marg _ i u).trans h

end KM.PartA
