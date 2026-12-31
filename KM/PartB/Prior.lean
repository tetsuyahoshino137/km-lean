import KM.PartB.PriorTargets
import KM.PartB.Grid

/-!
## The two measures and deletion of null commitment types

First sum over the labels of the draws and the labels (i,w,c) of
commitments. These are not extra observations. In the restriction step
we integrate over the retained profiles using their injective map to the
initial profiles, whose complement has zero mass for both measures.
-/

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type}

theorem comProfileStatement_proved (A : I → Type) (H J : ℕ) : ComProfileStatement A H J := by
  intro i w c d
  constructor
  · intro h j hj
    simpa only [comProfile, if_neg hj, Sum.inr.injEq] using congrFun h j
  · intro h
    funext j
    by_cases hj : j = i
    · simp only [comProfile, if_pos hj]
    · simp only [comProfile, if_neg hj, h j hj]

section Components

variable (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ)

theorem unitMass_pos (hJ : 0 < J) : 0 < unitMass A H J := by
  letI : NeZero J := ⟨hJ.ne'⟩
  unfold unitMass
  positivity

theorem mainNonnegStatement_proved : MainNonnegStatement A H J := by
  intro hJ t
  letI : NeZero J := ⟨hJ.ne'⟩
  have hp := (drawStatement_proved A H J).1.1
  exact Finset.sum_nonneg fun s _ => ite_nonneg (hp s) le_rfl

theorem atomNonnegStatement_proved : AtomNonnegStatement A H J b := by
  intro w c
  unfold comAtom
  split
  next ht => exact mul_nonneg (by unfold unitMass; positivity) (ht c).1
  next => exact le_rfl

theorem comNonnegStatement_proved : ComNonnegStatement A H J b := by
  intro t
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun c _ =>
    ite_nonneg (atomNonnegStatement_proved A H J b w c) le_rfl

private theorem rawMain_witness (t : RawState A H J) (ht : rawMain A H J t ≠ 0) :
    ∃ s : ∀ i, SeqTy A H J i, rawSeq s = t := by
  unfold rawMain at ht
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  refine ⟨s, ?_⟩
  by_contra h
  exact hs (if_neg h)

theorem mainSupportStatement_proved : MainSupportStatement A H J := by
  intro t ht i
  obtain ⟨s, rfl⟩ := rawMain_witness A H J t ht.ne'
  exact ⟨s i, rfl⟩

private theorem rawCom_witness (t : RawState A H J) (ht : rawCom A H J b t ≠ 0) :
    ∃ i w c, comProfile i w c = t := by
  unfold rawCom at ht
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  refine ⟨i,w,c,?_⟩
  by_contra h
  exact hc (if_neg h)

theorem uniqueSequenceStatement_proved : UniqueSequenceStatement A H J b := by
  intro t ht
  obtain ⟨i,w,c,rfl⟩ := rawCom_witness A H J b t ht.ne'
  refine ⟨i, ⟨w, by simp [comProfile]⟩, ?_⟩
  rintro j ⟨v, hv⟩
  by_contra hj
  simp [comProfile, hj] at hv

theorem commitmentSupportStatement_proved : CommitmentSupportStatement A H J b := by
  intro hI t ht
  obtain ⟨i, _, huniq⟩ := uniqueSequenceStatement_proved A H J b t ht
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hI i
  cases he : t j with
  | inl w => exact (hj (huniq j ⟨w, he⟩)).elim
  | inr a => exact ⟨j,a,he⟩

theorem disjointStatement_proved : DisjointStatement A H J b := by
  intro hI t ht
  by_contra h
  obtain ⟨j,a,hj⟩ := commitmentSupportStatement_proved A H J b hI t
    (lt_of_le_of_ne (comNonnegStatement_proved A H J b t) (Ne.symm h))
  obtain ⟨w,hw⟩ := mainSupportStatement_proved A H J t ht j
  rw [hj] at hw
  contradiction

private theorem sum_rawMain (f : RawState A H J → ℝ) :
    (∑ t, rawMain A H J t * f t) =
      ∑ s : ∀ i, SeqTy A H J i,
        rawPrior (SigB A J) H (fun _ : I => SigB A J) s * f (rawSeq s) := by
  simp only [rawMain, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]

private theorem sum_rawCom (f : RawState A H J → ℝ) :
    (∑ t, rawCom A H J b t * f t) =
      ∑ i : I, ∑ w : SeqB A H J, ∑ c : ActionProfile I A,
        comAtom b w c * f (comProfile i w c) := by
  simp only [rawCom, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]

private theorem sum_rawCom_at (i : I) (w : SeqB A H J) (f : RawState A H J → ℝ) :
    (∑ t, if t i = .inl w then rawCom A H J b t * f t else 0) =
      ∑ c, comAtom b w c * f (comProfile i w c) := by
  have h := sum_rawCom A H J b (fun t => if t i = .inl w then f t else 0)
  simp only [mul_ite, mul_zero] at h
  rw [h, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
    · simp only [comProfile, ↓reduceIte]
    · intro v _ hv
      simp [comProfile, hv]
  · intro j _ hj
    simp [comProfile, Ne.symm hj]

theorem rawMainAtStatement_proved : RawMainAtStatement A H J := by
  intro hJ i w
  letI : NeZero J := ⟨hJ.ne'⟩
  have h := sum_rawMain A H J (fun t => if t i = .inl w then 1 else 0)
  simp only [rawSeq, Sum.inl.injEq, mul_ite, mul_one, mul_zero] at h
  refine h.trans (Eq.trans ?_ ((typesStatement_proved A H J).2.2 i w))
  apply Finset.sum_congr rfl
  intro s _
  by_cases he : s i = w <;> simp only [he, ↓reduceIte]

private theorem sum_comAtom (w : SeqB A H J) :
    (∑ c, comAtom b w c) = unitMass A H J * omega b w := by
  by_cases ht : typical b w <;> simp [comAtom, omega, ht, Finset.mul_sum]

theorem rawComAtStatement_proved : RawComAtStatement A H J b := by
  intro i w
  simpa only [mul_one] using
    (sum_rawCom_at A H J b i w (fun _ => 1)).trans
      (by simpa only [mul_one] using sum_comAtom A H J b w)

theorem mainTotalStatement_proved : MainTotalStatement A H J := by
  intro hJ
  letI : NeZero J := ⟨hJ.ne'⟩
  have h := sum_rawMain A H J (fun _ => 1)
  simp only [mul_one] at h
  exact h.trans (drawStatement_proved A H J).1.2

theorem comTotalStatement_proved : ComTotalStatement A H J b := by
  have h := sum_rawCom A H J b (fun _ => 1)
  simp only [mul_one, sum_comAtom A H J b, unitMass, one_div_mul_eq_div] at h
  unfold ComTotalStatement bigOmega avg
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => (Finset.sum_div _ _ _).symm

theorem bigOmega_nonneg : 0 ≤ bigOmega A H J b := by
  rw [← comTotalStatement_proved A H J b]
  exact Finset.sum_nonneg fun t _ => comNonnegStatement_proved A H J b t

theorem one_add_bigOmega_pos : 0 < 1 + bigOmega A H J b :=
  add_pos_of_pos_of_nonneg one_pos (bigOmega_nonneg A H J b)

theorem priorBeforeNonnegStatement_proved : PriorBeforeNonnegStatement A H J b := by
  intro hJ t
  exact div_nonneg (add_nonneg (mainNonnegStatement_proved A H J hJ t)
    (comNonnegStatement_proved A H J b t)) (one_add_bigOmega_pos A H J b).le

theorem priorBeforeTotalStatement_proved : PriorBeforeTotalStatement A H J b := by
  intro hJ
  unfold priorBefore
  rw [← Finset.sum_div, Finset.sum_add_distrib, mainTotalStatement_proved A H J hJ,
    comTotalStatement_proved A H J b, div_self (one_add_bigOmega_pos A H J b).ne']

end Components

section Embedding

variable {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] {H J : ℕ} {b : ℝ}

theorem omega_nonneg (b : ℝ) (w : SeqB A H J) : 0 ≤ omega b w := by
  unfold omega
  split
  next ht => exact Finset.sum_nonneg fun c _ => (ht c).1
  next => exact le_rfl

theorem one_add_omega_pos (b : ℝ) (w : SeqB A H J) : 0 < 1 + omega b w :=
  add_pos_of_pos_of_nonneg one_pos (omega_nonneg b w)

private theorem rawOf_injective (i : I) :
    Function.Injective (rawOf : TyB A H J b i → RawTy A H J i) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩

theorem castRaw_injective :
    Function.Injective (castRaw : StateB A H J b → RawState A H J) := by
  intro s t h
  exact funext fun i => rawOf_injective i (congrFun h i)

private theorem castRaw_inl (t : StateB A H J b) (i : I) (w : SeqB A H J) :
    castRaw t i = .inl w ↔ t i = .inl w :=
  (rawOf_injective (A := A) (H := H) (J := J) (b := b) i).eq_iff (a := t i) (b := .inl w)

theorem com_opponents {t : StateB A H J b} {i : I} {w : SeqB A H J}
    (ht : 0 < comMass t) (hi : t i = .inl w) : ∀ j, j ≠ i → ∃ a, t j = .inr a := by
  intro j hj
  cases he : t j with
  | inr a => exact ⟨a,rfl⟩
  | inl v =>
    have hu := uniqueSequenceStatement_proved A H J b (castRaw t) ht
    exact (hj (hu.unique ⟨v, (castRaw_inl t j v).mpr he⟩
      ⟨w, (castRaw_inl t i w).mpr hi⟩)).elim

theorem priorB_eq (t : StateB A H J b) :
    priorB t = (mainMass t + comMass t) / (1 + bigOmega A H J b) := rfl

private theorem main_zero_off {t : StateB A H J b} (hm : ¬ isMain t) : mainMass t = 0 := by
  by_contra hn
  obtain ⟨s,hs⟩ := rawMain_witness A H J (castRaw t) hn
  exact hm fun i => ⟨s i, (castRaw_inl t i (s i)).mp (congrFun hs.symm i)⟩

private theorem com_zero_on (hI : 2 ≤ Fintype.card I) {t : StateB A H J b}
    (hm : isMain t) : comMass t = 0 := by
  by_contra hn
  obtain ⟨j,a,hj⟩ := commitmentSupportStatement_proved A H J b hI (castRaw t)
    (lt_of_le_of_ne (comNonnegStatement_proved A H J b (castRaw t)) (Ne.symm hn))
  obtain ⟨w,hw⟩ := hm j
  have he := (castRaw_inl t j w).mpr hw
  rw [hj] at he
  contradiction

theorem main_eq_ite (hI : 2 ≤ Fintype.card I) (t : StateB A H J b) :
    (if isMain t then priorB t else 0) = mainMass t / (1 + bigOmega A H J b) := by
  by_cases hm : isMain t
  · rw [if_pos hm, priorB_eq, com_zero_on hI hm, add_zero]
  · rw [if_neg hm, main_zero_off hm, zero_div]

theorem com_eq_ite (hI : 2 ≤ Fintype.card I) (t : StateB A H J b) :
    (if ¬ isMain t then priorB t else 0) = comMass t / (1 + bigOmega A H J b) := by
  by_cases hm : isMain t
  · rw [if_neg (not_not.mpr hm), com_zero_on hI hm, zero_div]
  · rw [if_pos hm, priorB_eq, main_zero_off hm, zero_add]

/-- A positive state witnesses the positivity of every marginal at that state. -/
private theorem in_range_of_pos (hJ : 0 < J) {x : RawState A H J}
    (hx : 0 < priorBefore A H J b x) :
    x ∈ Set.range (castRaw : StateB A H J b → RawState A H J) := by
  have liftOne (i : I) : ∃ y : TyB A H J b i, rawOf y = x i := by
    have hi : 0 < rawMarg A H J b i (x i) := by
      refine Finset.sum_pos' (fun t _ =>
        ite_nonneg (priorBeforeNonnegStatement_proved A H J b hJ t) le_rfl) ?_
      exact ⟨x, Finset.mem_univ _, by rw [if_pos rfl]; exact hx⟩
    cases he : x i with
    | inl w => exact ⟨.inl w, rfl⟩
    | inr a =>
      rw [he] at hi
      exact ⟨.inr ⟨a,hi⟩, rfl⟩
  choose t ht using liftOne
  exact ⟨t, funext ht⟩

private theorem prior_zero_outside (hJ : 0 < J) (x : RawState A H J)
    (hx : x ∉ Set.range (castRaw : StateB A H J b → RawState A H J)) :
    priorBefore A H J b x = 0 :=
  le_antisymm (le_of_not_gt fun hp => hx (in_range_of_pos hJ hp))
    (priorBeforeNonnegStatement_proved A H J b hJ x)

private theorem com_zero_outside (hJ : 0 < J) (x : RawState A H J)
    (hx : x ∉ Set.range (castRaw : StateB A H J b → RawState A H J)) :
    rawCom A H J b x = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne (comNonnegStatement_proved A H J b x) (Ne.symm hn)
  exact hx (in_range_of_pos hJ (div_pos (add_pos_of_nonneg_of_pos
    (mainNonnegStatement_proved A H J hJ x) hp) (one_add_bigOmega_pos A H J b)))

end Embedding

private theorem sum_slice_split {T : Type} [Fintype T] (p q : T → ℝ) (d : ℝ)
    (B : T → Prop) [DecidablePred B] :
    (∑ t, if B t then (p t + q t) / d else 0) =
    ((∑ t, if B t then p t else 0) + (∑ t, if B t then q t else 0)) / d := by
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : B t <;> simp [h]

section Retained

variable (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ)

theorem sequencePositiveStatement_proved : SequencePositiveStatement A H J b := by
  intro hJ i w
  unfold rawMarg priorBefore
  rw [sum_slice_split, rawMainAtStatement_proved A H J hJ i w,
    rawComAtStatement_proved A H J b i w]
  exact div_pos (add_pos_of_pos_of_nonneg (unitMass_pos A H J hJ)
    (mul_nonneg (unitMass_pos A H J hJ).le (omega_nonneg b w))) (one_add_bigOmega_pos A H J b)

theorem restrictionStatement_proved : RestrictionStatement A H J b := by
  intro hJ f
  apply Fintype.sum_of_injective castRaw castRaw_injective
  · intro x hx
    rw [prior_zero_outside hJ x hx, zero_mul]
  · intro t
    rfl

theorem priorNonnegStatement_proved : PriorNonnegStatement A H J b :=
  fun hJ t => priorBeforeNonnegStatement_proved A H J b hJ (castRaw t)

theorem priorTotalStatement_proved : PriorTotalStatement A H J b := by
  intro hJ
  have h := restrictionStatement_proved A H J b hJ (fun _ => 1)
  simp only [mul_one] at h
  exact h.trans (priorBeforeTotalStatement_proved A H J b hJ)

theorem retainedMarginalStatement_proved : RetainedMarginalStatement A H J b := by
  intro hJ i ti
  have h := restrictionStatement_proved A H J b hJ (fun t => if t i = rawOf ti then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro t _
  have he : castRaw t i = rawOf ti ↔ t i = ti := (rawOf_injective i).eq_iff
  simp only [he]

theorem retainedPositiveStatement_proved : RetainedPositiveStatement A H J b := by
  intro hJ i ti
  rw [retainedMarginalStatement_proved A H J b hJ i ti]
  cases ti with
  | inl w => exact sequencePositiveStatement_proved A H J b hJ i w
  | inr a => exact a.property

theorem sum_main (f : StateB A H J b → ℝ) :
    (∑ t, mainMass t * f t) =
      ∑ s : ∀ i, SeqTy A H J i,
        rawPrior (SigB A J) H (fun _ : I => SigB A J) s * f (seqProfile s b) := by
  have he (s : ∀ i, SeqTy A H J i) (t : StateB A H J b) :
      rawSeq s = castRaw t ↔ seqProfile s b = t :=
    castRaw_injective.eq_iff (a := seqProfile s b) (b := t)
  simp only [mainMass, rawMain, Finset.sum_mul, ite_mul, zero_mul, he]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]

theorem sum_main_total (hJ : 0 < J) : (∑ t : StateB A H J b, mainMass t) = 1 := by
  have h := (sum_main A H J b (fun _ => 1)).trans (sum_rawMain A H J (fun _ => 1)).symm
  simp only [mul_one] at h
  exact h.trans (mainTotalStatement_proved A H J hJ)

theorem mainAtStatement_proved : MainAtStatement A H J b := by
  intro hJ i w
  refine Eq.trans ?_ (rawMainAtStatement_proved A H J hJ i w)
  apply Fintype.sum_of_injective castRaw castRaw_injective
  · intro x hx
    have he : rawMain A H J x = 0 := by
      by_contra hn
      obtain ⟨s,hs⟩ := rawMain_witness A H J x hn
      exact hx ⟨seqProfile s b,hs⟩
    simp [he]
  · intro t
    simp only [castRaw_inl, mainMass]

theorem comAtStatement_proved : ComAtStatement A H J b := by
  intro hJ i w
  refine Eq.trans ?_ (rawComAtStatement_proved A H J b i w)
  apply Fintype.sum_of_injective castRaw castRaw_injective
  · intro x hx
    simp [com_zero_outside hJ x hx]
  · intro t
    simp only [castRaw_inl, comMass]

theorem sum_com (hJ : 0 < J) :
    (∑ t : StateB A H J b, comMass t) = bigOmega A H J b := by
  apply Eq.trans _ (comTotalStatement_proved A H J b)
  exact Fintype.sum_of_injective castRaw castRaw_injective _ _ (com_zero_outside hJ) (fun _ => rfl)

private theorem rawCom_pos_at (i : I) (w : SeqB A H J) (c : ActionProfile I A)
    (h : 0 < comAtom b w c) : 0 < rawCom A H J b (comProfile i w c) := by
  have hn (j : I) (v : SeqB A H J) (d : ActionProfile I A) :
      0 ≤ if comProfile j v d = comProfile i w c then comAtom b v d else 0 :=
    ite_nonneg (atomNonnegStatement_proved A H J b v d) le_rfl
  have hv (j : I) (v : SeqB A H J) := Finset.sum_nonneg
    (s := Finset.univ) (fun d _ => hn j v d)
  refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun v _ => hv j v)
    ⟨i, Finset.mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun v _ => hv i v) ⟨w, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun d _ => hn i w d) ⟨c, Finset.mem_univ _, by rw [if_pos rfl]; exact h⟩

/-- At a given sequence type we can integrate a function specified only
on retained states. On each contributing state it can be evaluated from
the commitment actions. Terms of zero mass need no retained representative. -/
theorem sum_com_at (hJ : 0 < J) (i : I) (w : SeqB A H J)
    (f : StateB A H J b → ℝ) (f' : ActionProfile I A → ℝ)
    (hf : ∀ (t : StateB A H J b) c, castRaw t = comProfile i w c → f t = f' c) :
    (∑ t, if t i = .inl w then comMass t * f t else 0) =
    if typical b w then ∑ c, unitMass A H J * mean b w c * f' c else 0 := by
  let F : RawState A H J → ℝ := fun x =>
    if h : x ∈ Set.range (castRaw : StateB A H J b → RawState A H J) then f h.choose else 0
  have he (t : StateB A H J b) : F (castRaw t) = f t := by
    have h : castRaw t ∈ Set.range (castRaw : StateB A H J b → RawState A H J) := ⟨t,rfl⟩
    unfold F
    rw [dif_pos h, castRaw_injective h.choose_spec]
  calc
    _ = ∑ x, if x i = .inl w then rawCom A H J b x * F x else 0 := by
      apply Fintype.sum_of_injective castRaw castRaw_injective
      · intro x hx
        simp [com_zero_outside hJ x hx]
      · intro t
        simp only [castRaw_inl, comMass, he]
    _ = ∑ c, comAtom b w c * F (comProfile i w c) := sum_rawCom_at A H J b i w F
    _ = ∑ c, comAtom b w c * f' c := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hz : comAtom b w c = 0
      · rw [hz, zero_mul, zero_mul]
      have hc := rawCom_pos_at A H J b i w c
        (lt_of_le_of_ne (atomNonnegStatement_proved A H J b w c) (Ne.symm hz))
      have hr : comProfile i w c ∈ Set.range (castRaw : StateB A H J b → RawState A H J) := by
        by_contra h
        exact hc.ne' (com_zero_outside hJ _ h)
      obtain ⟨t,ht⟩ := hr
      rw [← ht, he, hf t c ht]
    _ = _ := by by_cases h : typical b w <;> simp [comAtom, h]

end Retained

variable {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] {H J : ℕ} {b : ℝ} {g : BaseGame I A}

theorem payoffBoundedStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) :
    PayoffBoundedStatement g H J b := by
  let F := fun i a (t : StateB A H J b) => |payoffB g i a t|
  have hn (i : I) (a : ActionProfile I A) (t : StateB A H J b) : 0 ≤ F i a t := abs_nonneg _
  have ha (i : I) (a : ActionProfile I A) := Finset.sum_nonneg
    (s := Finset.univ) (fun t _ => hn i a t)
  have hi (i : I) := Finset.sum_nonneg (s := Finset.univ) (fun a _ => ha i a)
  refine ⟨∑ i, ∑ a, ∑ t, F i a t, Finset.sum_nonneg fun i _ => hi i, ?_⟩
  intro i a t
  exact le_trans (Finset.single_le_sum (fun x _ => hn i a x) (Finset.mem_univ t))
    (le_trans (Finset.single_le_sum (fun x _ => ha i x) (Finset.mem_univ a))
      (Finset.single_le_sum (fun x _ => hi x) (Finset.mem_univ i)))

theorem constructionStatement_proved (g : BaseGame I A) (H J : ℕ) (b : ℝ) :
    ConstructionStatement g H J b := by
  intro hJ
  refine ⟨priorNonnegStatement_proved A H J b hJ, (hasSum_fintype _).summable, ?_, ?_,
    payoffBoundedStatement_proved g H J b⟩
  · rw [tsum_fintype]
    exact priorTotalStatement_proved A H J b hJ
  · intro i ti
    unfold typeMarginal DiscreteProb.eventMass
    rw [tsum_fintype]
    refine lt_of_lt_of_eq (retainedPositiveStatement_proved A H J b hJ i ti) ?_
    apply Finset.sum_congr rfl
    intro t _
    simp only [Set.mem_setOf_eq]

theorem marginal_seq (v : ValidData g H J b) (hJ : 0 < J) (i : I) (w : SeqB A H J) :
    (gameB v).marginal i (.inl w) =
      unitMass A H J * (1 + omega b w) / (1 + bigOmega A H J b) := by
  unfold Elaboration.marginal gameB typeMarginal DiscreteProb.eventMass
  rw [tsum_fintype]
  calc
    _ = ∑ t : StateB A H J b, if t i = .inl w then priorB t else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [Set.mem_setOf_eq]
    _ = _ := by
      rw [mul_add, mul_one, ← comAtStatement_proved A H J b hJ i w]
      rw [← mainAtStatement_proved A H J b hJ i w]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t i = .inl w <;> simp [h, priorB_eq]

end KM.PartB
