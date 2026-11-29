import KM.V3.ProofTargets
import KM.V3.ComparisonComponent
import KM.V3.SignalComponent
import KM.V3.Threshold
import KM.ProductTV

noncomputable section
open Classical
open scoped BigOperators

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

private theorem game_bound (i : I) (a : ActionProfile I A) : |D.g i a| ≤ payoffBound D.g :=
  le_csSup (Set.finite_range _).bddAbove ⟨(i,a),rfl⟩

private theorem game_bound_nonneg : 0 ≤ payoffBound D.g :=
  Real.sSup_nonneg (by rintro _ ⟨_,rfl⟩; exact abs_nonneg _)

private def actionValue (σ : D.Strategy) (i : I) (a : A i) (t : D.Profile) : ℝ :=
  ∑ c : Opp A i, D.g i (Geometry.insert i a c) *
    ∏ j : {j : I // j ≠ i}, σ j.val (t j.val) (c j)

private theorem actionValue_bound (σ : D.Strategy) (i : I) (a : A i) (t : D.Profile) :
    |D.actionValue σ i a t| ≤ payoffBound D.g := by
  let p := fun (j : {j : I // j ≠ i}) => (σ j.val (t j.val)).mass
  have hp : IsProbability (jointLaw p) := by
    constructor
    · intro c
      exact Finset.prod_nonneg fun j _ => (σ j.val (t j.val)).nonneg (c j)
    · change (∑ c : Opp A i, ∏ j, (σ j.val (t j.val)) (c j)) = 1
      rw [← Fintype.prod_sum]
      simp only [DiscreteProb.finite_total, Finset.prod_const_one]
  change |∑ c, D.g i (Geometry.insert i a c) * jointLaw p c| ≤ _
  calc
    _ ≤ ∑ c, |D.g i (Geometry.insert i a c)*jointLaw p c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, payoffBound D.g * jointLaw p c := by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul, abs_of_nonneg (hp.1 c)]
      exact mul_le_mul_of_nonneg_right (D.game_bound i _) (hp.1 c)
    _ = _ := by rw [← Finset.mul_sum, hp.2, mul_one]

private theorem originalNumerator (m : D.Profile → ℝ) (σ : D.Strategy) (i : I) (o : D.Original)
    (a : A i) : D.numerator m σ i (D.orig i o) a =
      ∑ t, m t * (if t i = D.orig i o then D.actionValue σ i a t else 0) := by
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = D.orig i o
  · simp [ht,actionValue,payoff,orig]
  · simp [ht]

theorem comparisonContributionStatement_proved : D.ComparisonContributionStatement := by
  intro h σ he i o
  have G0 := D.game_bound_nonneg
  have Hδ := D.delta_bound o
  have hr := D.refMarginal_pos o
  have hj : 0 < (D.J : ℝ) := by exact_mod_cast D.J_pos
  have hpos (t : D.Profile) : 0 ≤ D.pi3 t := by
    unfold pi3 kappa
    split_ifs
    · exact div_nonneg Hδ.1 (by positivity)
    · exact le_rfl
  have htarget : 0 ≤ payoffBound D.g * (D.b / D.J) * D.refMarginal o :=
    mul_nonneg (mul_nonneg G0 (div_nonneg D.b_pos.le hj.le)) hr.le
  apply (pi_norm_le_iff_of_nonneg htarget).mpr
  intro a
  rw [Real.norm_eq_abs, D.originalNumerator]
  calc
    _ ≤ ∑ t : D.Profile, |D.pi3 t * (if t i = D.orig i o then D.actionValue σ i a t else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, D.pi3 t * payoffBound D.g := by
      apply Finset.sum_le_sum
      intro t _
      rw [abs_mul, abs_of_nonneg (hpos t)]
      apply mul_le_mul_of_nonneg_left _ (hpos t)
      split_ifs
      · exact D.actionValue_bound _ _ _ _
      · simpa using G0
    _ = D.delta * payoffBound D.g := by rw [← Finset.sum_mul,D.total_pi3]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right Hδ.2 G0]

private theorem commit_action (σ : D.Strategy) (hp : ∀ i a, σ i (D.commit i a) a = 1)
    (j : I) (c a : A j) : σ j (D.commit j c) a = if a = c then 1 else 0 := by
  split_ifs with h
  · subst a; exact hp j c
  · apply le_antisymm _ ((σ j (D.commit j c)).nonneg a)
    have H := Finset.sum_pair (f := (σ j (D.commit j c)).mass) h
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (s := {a,c}) (t := Finset.univ)
      (Finset.subset_univ _) (fun i _ _ => (σ j (D.commit j c)).nonneg i)
    rw [H, (σ j (D.commit j c)).finite_total, hp] at hh
    linarith

theorem signalContribution_of_added (F : D.AddedTypesStatement) : D.SignalContributionStatement := by
  intro h σ he i o a
  have hp := (F h σ he).1
  let L := fun t : D.Profile => if t i = D.orig i o then D.actionValue σ i a t else 0
  have val (c : Opp A i) : L (D.signalProfile i o c) = D.g i (Geometry.insert i a c) := by
    simp only [L, signalProfile, actionValue]
    rw [Fintype.sum_eq_single c]
    · simp [fun j : {j : I // j ≠ i} => j.property, hp]
    · intro z hzc
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hzc
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [j.property, D.commit_action σ hp, hj]
  have sum_t (j : I) (u : D.Original) (c : Opp A j) (w : ℝ) :
      (∑ t : D.Profile, (if D.signalSupport t j u c then w else 0) * L t) =
        w * L (D.signalProfile j u c) := by
    letI : Nonempty D.Profile := ⟨D.signalProfile j u c⟩
    simp_rw [D.signalSupport_iff, ite_mul, zero_mul]
    simp
  rw [D.originalNumerator]
  change (∑ t, D.pi4 t * L t) = _
  simp only [pi4, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset D.Profile)) (t := (Finset.univ : Finset D.Original))]
  have HH (j : I) (u : D.Original) :
      (∑ t : D.Profile, ∑ c : Opp A j,
        (if D.signalSupport t j u c then D.b * signal u.2.2 * D.refMarginal u * D.q0 j c else 0) * L t) =
      ∑ c : Opp A j, (D.b * signal u.2.2 * D.refMarginal u * D.q0 j c) * L (D.signalProfile j u c) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => sum_t j u c _
  simp_rw [HH]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single o]
    · simp_rw [val]
      unfold v score
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    · intro u hu
      apply Finset.sum_eq_zero
      intro c _
      simp [L, signalProfile, orig, hu]
  · intro j hj
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro c _
    simp [L, signalProfile, Ne.symm hj, orig, commit]

include D in
private theorem block_count (i : I) :
    (∑ j : {j : I // j ≠ i}, (Fintype.card (A j.val) - 1 : ℝ)) ≤ Fintype.card (Coord A) := by
  have h (j : I) : (Fintype.card (A j) - 1 : ℝ) = (Fintype.card (Cut A j) : ℝ) := by
    simp only [Cut, Fintype.card_fin]
    rw [Nat.cast_sub (by have := D.hA j; omega), Nat.cast_one]
  simp_rw [h]
  rw [show Fintype.card (Coord A) = ∑ j : I, Fintype.card (Cut A j) from Fintype.card_sigma, Nat.cast_sum]
  have hh := Fintype.sum_subtype_add_sum_subtype (fun j : I => j ≠ i) (fun j => (Fintype.card (Cut A j) : ℝ))
  rw [← hh]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

private theorem score_diff (i : I) (p q : Opp A i → ℝ) (a : A i) :
    |score D.g i p a - score D.g i q a| ≤ 2 * payoffBound D.g * tv p q := by
  unfold score tv
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ c, |p c-q c| * payoffBound D.g := by
      apply Finset.sum_le_sum
      intro c _
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (D.game_bound _ _) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

private theorem tv_transfer {B : Type} [s : Fintype B] {t : Fintype B} (p q : B → ℝ)
    (r : ℝ) (h : @tv B t p q ≤ r) : @tv B s p q ≤ r := by
  cases Subsingleton.elim t s
  exact h

private theorem product_tv {T : Type} [hT : Fintype T] [hd : DecidableEq T] {B : T → Type} [hB : ∀ t, Fintype (B t)]
    (p q : ∀ t, B t → ℝ) (hp : ∀ t, IsProbability (p t)) (hq : ∀ t, IsProbability (q t)) :
    tv (jointLaw p) (jointLaw q) ≤ ∑ t, tv (p t) (q t) :=
  tv_transfer (s := @Pi.instFintype T B hd hT hB) (t := @Pi.instFintype T B (Classical.decEq T) hT hB)
    _ _ _ (tv_jointLaw_le_sum hp hq)

set_option maxHeartbeats 600000 in
theorem largeError_of_added (F : D.AddedTypesStatement) : D.LargeErrorStatement := by
  intro h σ he i x
  let G := payoffBound D.g
  let q := fun j : {j : I // j ≠ i} => D.phiHat σ x i j.val j.property
  let q' := fun j : {j : I // j ≠ i} => phi D.b (D.X σ x.val) j.val
  have hj : 0 < (D.J : ℝ) := by exact_mod_cast D.J_pos
  have hg : 0 ≤ G := D.game_bound_nonneg
  have hq (j) : IsProbability (q j) := by
    constructor
    · intro a
      apply div_nonneg _ hj.le
      exact Finset.sum_nonneg fun r _ => (σ _ _).nonneg _
    · change ∑ a : A j.val, (∑ r : Fin D.J,
          σ j.val (D.threshold j.val x i (Ne.symm j.property) r) a) / D.J = 1
      rw [← Finset.sum_div, Finset.sum_comm]
      simp only [DiscreteProb.finite_total, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, div_self hj.ne']
  have hq' (j) : IsProbability (q' j) := phi_probability _ _ _ (by have := D.hA j.val; omega)
  have hF := (F h σ he).2.2.2 x i
  let w := fun j : {j : I // j ≠ i} => 2 * (Fintype.card (A j.val) - 1 : ℝ)/D.J
  have hw (j : {j : I // j ≠ i}) : 0 ≤ w j := by
    apply div_nonneg _ hj.le
    have := D.hA j.val
    have : (2 : ℝ) ≤ Fintype.card (A j.val) := by exact_mod_cast this
    linarith
  have ht : tv (jointLaw q) (jointLaw q') ≤ ∑ j, w j :=
    (product_tv q q' hq hq').trans (Finset.sum_le_sum fun j _ => hF j.val j.property)
  constructor
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * G)
      (Finset.sum_nonneg fun j _ => hw j))).mpr
    intro a
    change |score D.g i (jointLaw q) a - score D.g i (jointLaw q') a| ≤ _
    exact (D.score_diff i _ _ a).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  · have HC := D.block_count i
    have HE : (∑ j, w j) =
        (2 * (∑ j : {j : I // j ≠ i}, (Fintype.card (A j.val)-1 : ℝ)))/D.J := by
      dsimp [w]
      rw [Finset.mul_sum,Finset.sum_div]
    change 2*G*(∑ j, w j) ≤ 4*G*Fintype.card (Coord A)/D.J
    rw [HE, ← mul_div_assoc, div_le_div_iff_of_pos_right hj]
    nlinarith only [mul_le_mul_of_nonneg_left HC hg]

end KM.V3.Prior.Data
