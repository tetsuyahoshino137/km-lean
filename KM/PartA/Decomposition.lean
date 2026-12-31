import KM.PartA.Experiment

/-! The shared-word event and the action distribution conditional on it.
All identities here hold for arbitrary finite signal and private-entry sets.
-/
noncomputable section
open Classical
namespace KM.PartA

variable {Z : Type} {k l H : ℕ}

theorem shares_of_le (s : Word Z k) (r : Word Z l) (h : k ≤ l) :
    shares s r ↔ pref r h = s := by
  exact ⟨fun ⟨_,h'⟩ => h', fun h' => ⟨h,h'⟩⟩

theorem shares_self (s r : Word Z k) : shares s r ↔ r = s :=
  shares_of_le s r (le_refl k)

theorem shares_snoc (s r : Word Z k) (z : Z) : shares s (extend r z) ↔ r = s := by
  rw [shares_of_le _ _ (Nat.le_succ k)]
  have he : pref (extend r z) (Nat.le_succ k) = r := by
    funext j
    exact Fin.snoc_castSucc (α := fun _ => Z) z r j
  rw [he]

theorem shares_next (s : Word Z k) (z : Z) (r : Word Z l) (h : k < l) :
    shares (extend s z) r ↔ shares s r ∧ r ⟨k,h⟩ = z := by
  rw [shares_of_le _ _ h, shares_of_le _ _ h.le]
  constructor
  · intro e
    constructor
    · funext j
      exact (congrFun e j.castSucc).trans (Fin.snoc_castSucc (α := fun _ => Z) z s j)
    · exact (congrFun e (Fin.last k)).trans (Fin.snoc_last (α := fun _ => Z) z s)
  · rintro ⟨e,hz⟩
    funext j
    induction j using Fin.lastCases with
    | last => exact hz.trans (Fin.snoc_last (α := fun _ => Z) z s).symm
    | cast j => exact (congrFun e j).trans (Fin.snoc_castSucc (α := fun _ => Z) z s j).symm

variable [Fintype Z]

/-- Partition a shared-word event according to the next shared entry. -/
theorem shares_partition (s : Word Z k) (r : Word Z l) (x : ℝ) (h : k < l) :
    (if shares s r then x else 0) =
    ∑ z, if shares (extend s z) r then x else 0 := by
  by_cases hs : shares s r <;> simp [shares_next s _ r h, hs]

theorem word_card_mul (Z : Type) [Fintype Z] {k l : ℕ} (h : k ≤ l) :
    Fintype.card (Word Z l) = Fintype.card (Word Z k) * Fintype.card (Word Z (l-k)) := by
  simp only [Word, Fintype.card_fun, Fintype.card_fin, ← pow_add, Nat.add_sub_of_le h]

variable [Nonempty Z]

/-- The first k entries of a uniform length-l word are uniform. -/
theorem shares_fraction (s : Word Z k) (l : ℕ) :
    avg (fun r : Word Z l => if shares s r then 1 else 0) =
      if k ≤ l then (1 : ℝ) / Fintype.card (Word Z k) else 0 := by
  by_cases h : k ≤ l
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    have hs (t : Word Z k) (w : Word Z m) :
        shares s (Fin.appendEquiv k m (t,w)) ↔ t = s := by
      rw [shares_of_le _ _ h]
      have he : pref (Fin.appendEquiv k m (t,w)) h = t := by
        funext j
        exact Fin.append_left t w j
      rw [he]
    rw [if_pos h, avg, ← (Fin.appendEquiv (α := Z) k m).sum_comp, Fintype.sum_prod_type]
    simp only [hs, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq',
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, word_card_mul Z h,
      Nat.add_sub_cancel_left, Nat.cast_mul]
    field_simp
  · have hs (r : Word Z l) : ¬ shares s r := fun ⟨h',_⟩ => h h'
    simp [h, hs, paper_avg_const]

theorem sharedProb_eq (s : Word Z k) (hk : k ≤ H) :
    sharedProb H s = ((H+1-k : ℕ) : ℝ) / Fintype.card (Word Z k) / (H+1 : ℕ) := by
  let j : Fin (H+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hc : (Finset.univ.filter fun l : Fin (H+1) => k ≤ l.val) = Finset.Ici j := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    rfl
  unfold sharedProb
  simp only [shares_fraction]
  rw [avg, ← Finset.sum_filter, hc, Finset.sum_const, Fin.card_Ici, Fintype.card_fin]
  simp [j, div_eq_mul_inv]

theorem sharedProb_pos (s : Word Z k) (hk : k ≤ H) : 0 < sharedProb H s := by
  rw [sharedProb_eq s hk]
  have hn : 0 < H+1-k := by omega
  positivity

omit [Nonempty Z] in
/-- Averaging the remaining type over longer common words within C_s. -/
theorem shares_fiber {U : Type} [Fintype U] (s : Word Z k) (t : Word Z H × U)
    (hkl : k ≤ l) (hl : l ≤ H) :
    avg (fun r : Word Z l => if shares s r then fiberWeight r t else 0) =
      fiberWeight s t / Fintype.card (Word Z k) := by
  have ha := avg_fiberWeight_mul t hl (fun r => if shares s r then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, shares_of_le _ _ hkl] at ha
  simp only [shares_of_le _ _ hkl]
  rw [ha]
  have he : pref (pref t.1 hl) hkl = pref t.1 (hkl.trans hl) := rfl
  rw [he, fiberWeight, dif_pos (hkl.trans hl)]
  split_ifs
  · rw [Fintype.card_prod, word_card_mul Z (hkl.trans hl), Fintype.card_prod,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp

variable {I : Type} {V : I → Type} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable {A : I → Type} [∀ i, Fintype (A i)]
variable (σ : ∀ i, Obs Z H V i → DiscreteProb (A i))

theorem Q_prob (s : Word Z k) (hk : k ≤ H) (i : I) : IsProbability (Q σ s i) := by
  have hp := fiberWeight_prob (U := V i) s hk
  constructor
  · intro a
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hp.1 t) ((σ i t).nonneg a)
  · unfold Q
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, DiscreteProb.finite_total, mul_one]
    exact hp.2

omit [Nonempty Z] [∀ i, Nonempty (V i)] [∀ i, Fintype (A i)] in
theorem shares_Q (s : Word Z k) (i : I) (a : A i) (hkl : k ≤ l) (hl : l ≤ H) :
    avg (fun r : Word Z l => if shares s r then Q σ r i a else 0) =
      Q σ s i a / Fintype.card (Word Z k) := by
  have re (r : Word Z l) :
      (if shares s r then Q σ r i a else 0) =
        ∑ t, (if shares s r then fiberWeight r t else 0) * σ i t a := by
    by_cases hr : shares s r <;> simp [Q, hr]
  simp only [re, ← paper_avg_sum (fun t (r : Word Z l) =>
    (if shares s r then fiberWeight r t else 0) * σ i t a)]
  rw [Q, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  have e (f : Word Z l → ℝ) (b : ℝ) : avg (fun r => f r * b) = avg f * b := by
    unfold avg
    rw [← Finset.sum_mul, div_mul_eq_mul_div]
  rw [e (fun r => if shares s r then fiberWeight r t else 0), shares_fiber s t hkl hl,
    div_mul_eq_mul_div]

omit [∀ i, Nonempty (V i)] [∀ i, Fintype (A i)] in
theorem Q_extend (s : Word Z k) (hk : k < H) (i : I) (a : A i) :
    avg (fun z => Q σ (extend s z) i a) = Q σ s i a := by
  have h := shares_Q σ s i a (Nat.le_succ k) hk
  have he (z : Z) (r : Word Z k) : Fin.snocEquiv (fun _ : Fin (k+1) => Z) (z,r) = extend r z := rfl
  rw [avg, ← (Fin.snocEquiv (fun _ : Fin (k+1) => Z)).sum_comp, Fintype.sum_prod_type] at h
  simp only [he, shares_snoc, Fintype.sum_ite_eq'] at h
  have hc : Fintype.card (Word Z (k+1)) = Fintype.card (Word Z k) * Fintype.card Z := by
    simp [Word, pow_succ]
  rw [hc, Nat.cast_mul, mul_comm, ← div_div] at h
  exact (div_left_inj' (by positivity : (Fintype.card (Word Z k) : ℝ) ≠ 0)).mp h


variable [Fintype I]

omit [Nonempty Z] [∀ i, Nonempty (V i)] [∀ i, Fintype (A i)] in
/-- Conditional on the entire common word, the remaining draws factor. -/
theorem action_at_word (r : Word Z l) (a : ActionProfile I A) :
    (∑ t : ∀ i, Obs Z H V i, (∏ i, fiberWeight r (t i)) * ∏ i, σ i (t i) (a i)) =
      jointLaw (Q σ r) a := by
  unfold jointLaw Q
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

omit [Nonempty Z] [∀ i, Nonempty (V i)] [∀ i, Fintype (A i)] in
theorem sharedJoint_eq (s : Word Z k) (a : ActionProfile I A) :
    sharedJoint σ s a = avg fun l : Fin (H+1) => avg fun r : Word Z l.val =>
      if shares s r then jointLaw (Q σ r) a else 0 := by
  simp only [sharedJoint, action_at_word]

theorem mu_prob (s : Word Z k) (hk : k ≤ H) : IsProbability (mu σ s) := by
  have hp (l : Fin (H+1)) (r : Word Z l.val) : IsProbability (jointLaw (Q σ r)) :=
    jointLaw_isProbability (Q_prob σ r (Nat.le_of_lt_succ l.isLt))
  constructor
  · intro a
    apply div_nonneg _ (sharedProb_pos s hk).le
    rw [sharedJoint_eq]
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro l _
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro r _
    exact ite_nonneg ((hp l r).1 a) le_rfl
  · unfold mu
    rw [← Finset.sum_div]
    have he : (∑ a, sharedJoint σ s a) = sharedProb H s := by
      simp only [sharedJoint_eq, sharedProb, paper_avg_sum, Finset.sum_ite_irrel,
        Finset.sum_const_zero]
      congr 1
      funext l
      congr 1
      funext r
      rw [(hp l r).2]
    rw [he, div_self (sharedProb_pos s hk).ne']

theorem marg_mu (s : Word Z k) (hk : k ≤ H) (i : I) : marg (mu σ s) i = Q σ s i := by
  funext a
  have hterm (l : Fin (H+1)) (r : Word Z l.val) :
      marg (fun b => if shares s r then jointLaw (Q σ r) b else 0) i a =
      if shares s r then Q σ r i a else 0 := by
    by_cases hr : shares s r
    · simp only [if_pos hr, marg_jointLaw _ (Q_prob σ r (Nat.le_of_lt_succ l.isLt))]
    · simp [hr, marg]
  have hl (l : Fin (H+1)) :
      avg (fun r : Word Z l.val => if shares s r then Q σ r i a else 0) =
      avg (fun r : Word Z l.val => if shares s r then 1 else 0) * Q σ s i a := by
    rw [shares_fraction]
    by_cases he : k ≤ l.val
    · rw [if_pos he, shares_Q σ s i a he (Nat.le_of_lt_succ l.isLt), one_div_mul_eq_div]
    · have hs (r : Word Z l.val) : ¬shares s r := fun ⟨hs',_⟩ => he hs'
      simp [hs, he, paper_avg_const]
  have ha : marg (sharedJoint σ s) i a = sharedProb H s * Q σ s i a := by
    rw [show sharedJoint σ s = _ from funext (sharedJoint_eq σ s)]
    simp only [marg_avg, hterm, hl, sharedProb]
    unfold avg
    rw [← Finset.sum_mul, div_mul_eq_mul_div]
  have hq : marg (mu σ s) i a = marg (sharedJoint σ s) i a / sharedProb H s := by
    simp only [marg, mu, Finset.sum_div, ite_div, zero_div]
  rw [hq, ha, mul_div_cancel_left₀ _ (sharedProb_pos s hk).ne']

theorem marg_cont (s : Word Z k) (hk : k < H) (i : I) : marg (cont σ s) i = Q σ s i := by
  funext a
  unfold cont
  rw [marg_avg (fun z => mu σ (extend s z))]
  simp only [fun z => marg_mu σ (extend s z) hk i, Q_extend σ s hk]

omit [Nonempty Z] [∀ i, Nonempty (V i)] [∀ i, Fintype (A i)] in
theorem sharedJoint_split (s : Word Z k) (hk : k ≤ H) (a : ActionProfile I A) :
    sharedJoint σ s a = jointLaw (Q σ s) a / Fintype.card (Word Z k) / (H+1 : ℕ) +
      ∑ z, sharedJoint σ (extend s z) a := by
  let j : Fin (H+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  let value := fun {l : ℕ} (r : Word Z l) => jointLaw (Q σ r) a
  have he (l : Fin (H+1)) :
      avg (fun r : Word Z l.val => if shares s r then value r else 0) =
      (if l = j then value s / Fintype.card (Word Z k) else 0) +
        ∑ z, avg (fun r : Word Z l.val => if shares (extend s z) r then value r else 0) := by
    rcases lt_trichotomy l.val k with hl | hl | hl
    · have hn : l ≠ j := fun e => hl.ne (congrArg Fin.val e)
      have hs (r : Word Z l.val) : ¬ shares s r := fun ⟨h,_⟩ => hl.not_ge h
      have ht (z : Z) (r : Word Z l.val) : ¬ shares (extend s z) r :=
        fun ⟨h,_⟩ => hl.not_ge (Nat.le_of_succ_le h)
      simp [hs, ht, hn, avg]
    · have hj : l = j := Fin.ext hl
      subst l
      have ht (z : Z) (r : Word Z k) : ¬ shares (extend s z) r :=
        fun ⟨h,_⟩ => (Nat.not_succ_le_self k) h
      simp only [j, ↓reduceIte, shares_self, ht, avg, Fintype.sum_ite_eq',
        Finset.sum_const_zero, zero_div, add_zero]
    · have hn : l ≠ j := fun e => hl.ne (congrArg Fin.val e.symm)
      rw [if_neg hn, zero_add, paper_avg_sum (fun z (r : Word Z l.val) =>
        if shares (extend s z) r then value r else 0)]
      exact congrArg avg (funext fun r => shares_partition s r (value r) hl)
  simp only [sharedJoint_eq]
  unfold value at he
  unfold avg at he ⊢
  simp_rw [he]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', add_div, Fintype.card_fin, Finset.sum_comm,
    Finset.sum_div]


omit [∀ i, Nonempty (V i)] [∀ i, Fintype (A i)] in
theorem mu_last (s : Word Z H) : mu σ s = jointLaw (Q σ s) := by
  funext a
  have hm (z : Z) : sharedJoint σ (extend s z) a = 0 := by
    have hs (l : Fin (H+1)) (r : Word Z l.val) : ¬ shares (extend s z) r :=
      fun ⟨h,_⟩ => (Nat.not_le_of_gt l.isLt) h
    simp [sharedJoint, hs, avg]
  rw [mu, sharedJoint_split σ s (le_refl H), sharedProb_eq s (le_refl H)]
  simp only [hm, Finset.sum_const_zero, add_zero, Nat.add_sub_cancel_left, Nat.cast_one]
  field_simp

omit [∀ i, Nonempty (V i)] [∀ i, Fintype (A i)] in
theorem mu_step (s : Word Z k) (hk : k < H) (a : ActionProfile I A) :
    mu σ s a = 1 / ((H+1-k : ℕ) : ℝ) * jointLaw (Q σ s) a +
      ((H-k : ℕ) : ℝ) / ((H+1-k : ℕ) : ℝ) * cont σ s a := by
  have he (z : Z) : sharedJoint σ (extend s z) a =
      mu σ (extend s z) a *
      (((H-k : ℕ) : ℝ) / Fintype.card (Word Z (k+1)) / (H+1 : ℕ)) := by
    have h := div_mul_cancel₀ (sharedJoint σ (extend s z) a) (sharedProb_pos (extend s z) hk).ne'
    change _ = sharedJoint σ (extend s z) a at h
    rw [show ((H-k : ℕ) : ℝ) / Fintype.card (Word Z (k+1)) / (H+1 : ℕ) =
      sharedProb H (extend s z) by rw [sharedProb_eq _ hk, Nat.add_sub_add_right]]
    exact h.symm
  have hc : Fintype.card (Word Z (k+1)) = Fintype.card (Word Z k) * Fintype.card Z := by
    simp [Word, pow_succ]
  have hn : 0 < H+1-k := by omega
  rw [mu, sharedJoint_split σ s hk.le, sharedProb_eq s hk.le]
  simp only [he, ← Finset.sum_mul, hc, Nat.cast_mul, cont, avg]
  field_simp

theorem decompositionStatement_proved (Z : Type) [Fintype Z] [Nonempty Z] (H : ℕ)
    (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (A : I → Type) [∀ i, Fintype (A i)] :
    decompositionStatement Z H V A := by
  intro σ k s hk
  refine ⟨marg_mu σ s hk, fun h => ⟨mu_step σ s h, marg_cont σ s h⟩, ?_,
    Q_prob σ s hk, mu_prob σ s hk, sharedProb_eq s hk, sharedProb_pos s hk⟩
  rintro rfl
  exact mu_last σ s

end KM.PartA
