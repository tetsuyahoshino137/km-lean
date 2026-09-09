import KM.ChainCoordinates

/-! The exact sign and support argument for convex interpolation within one
face chain. This is the algebraic part of `lem:isotopy` Step 6. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

theorem nonnegative_sum_sign_eq {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, x i = 0 ↔ y i = 0) :
    SignType.sign (∑ i, x i) = SignType.sign (∑ i, y i) := by
  have hzero : (∑ i, x i) = 0 ↔ (∑ i, y i) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx i),
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy i)]
    exact forall_congr' (fun i => imp_congr_right (fun _ => hz i))
  by_cases h : (∑ i, x i) = 0
  · simp [h, hzero.mp h]
  · have hxpos : 0 < ∑ i, x i := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hx i)) (Ne.symm h)
    have hypos : 0 < ∑ i, y i := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hy i))
      (fun h' => h (hzero.mpr h'.symm))
    rw [sign_pos hxpos, sign_pos hypos]

theorem weak_weighted_sum_sign_eq {ι : Type*} [Fintype ι]
    (s : SignType) (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, weakSignConstraint s (x i)) (hy : ∀ i, weakSignConstraint s (y i))
    (hxy : ∀ i, SignType.sign (x i) = SignType.sign (y i)) :
    SignType.sign (∑ i, w i * x i) = SignType.sign (∑ i, w i * y i) := by
  have hz : ∀ i, w i * x i = 0 ↔ w i * y i = 0 := by
    intro i
    rw [← sign_eq_zero_iff, sign_mul, hxy i, ← sign_mul, sign_eq_zero_iff]
  cases s with
  | zero =>
    have hxs : (∑ i, w i * x i) = 0 := Finset.sum_eq_zero (fun i _ => by rw [hx i]; simp)
    have hys : (∑ i, w i * y i) = 0 := Finset.sum_eq_zero (fun i _ => by rw [hy i]; simp)
    simp [hxs, hys]
  | pos =>
    exact nonnegative_sum_sign_eq _ _
      (fun i => mul_nonneg (hw i) (hx i)) (fun i => mul_nonneg (hw i) (hy i)) hz
  | neg =>
    have h := nonnegative_sum_sign_eq (fun i => -(w i * x i)) (fun i => -(w i * y i))
      (fun i => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i) (hx i)))
      (fun i => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i) (hy i)))
      (fun i => by simpa only [neg_eq_zero] using hz i)
    simpa only [Finset.sum_neg_distrib, Left.sign_neg, neg_inj] using h

/-- On a single common weak sign cell, convex interpolation preserves each
exact row sign whenever the corresponding vertices have the same exact signs. -/
theorem weightedBelief_row_sign_eq {m k l : ℕ} (G H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) (w : Fin l → ℝ)
    (base moved : Fin l → Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, base i ∈ weakSignCell G s) (hm : ∀ i, moved i ∈ weakSignCell H s)
    (hsigns : ∀ i r, SignType.sign (dotProduct (evaluatedRow G r) (base i)) =
      SignType.sign (dotProduct (evaluatedRow H r) (moved i))) (r : RowLabel m k) :
    SignType.sign (dotProduct (evaluatedRow G r) (weightedBelief w base)) =
      SignType.sign (dotProduct (evaluatedRow H r) (weightedBelief w moved)) := by
  have heq (M : PayoffMatrix m k) (v : Fin l → Fin k → ℝ) :
      dotProduct (evaluatedRow M r) (weightedBelief w v) =
        ∑ i, w i * dotProduct (evaluatedRow M r) (v i) := by
    simp only [dotProduct, weightedBelief, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro c hc
    ring
  rw [heq, heq]
  exact weak_weighted_sum_sign_eq (s r) w _ _ hw
    (fun i => (hb i).2 r) (fun i => (hm i).2 r) (fun i => hsigns i r)

theorem weighted_correction_support {k l : ℕ} (w : Fin l → ℝ)
    (base moved : Fin l → Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i c, 0 ≤ moved i c)
    (hsupport : ∀ i c, moved i c = 0 → base i c = 0) (lam : ℝ) (c : Fin k)
    (hq : weightedBelief w moved c = 0) :
    weightedBelief w (fun i => correctionAtVertex (base i) (moved i) lam) c = 0 := by
  have hz : ∀ i, w i * moved i c = 0 := by
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hw j) (hm j c))).mp hq i (Finset.mem_univ i)
  apply Finset.sum_eq_zero
  intro i hi
  rcases mul_eq_zero.mp (hz i) with hwi | hmi
  · simp [hwi]
  · simp [correctionAtVertex, hmi, hsupport i c hmi]

#print axioms weightedBelief_row_sign_eq
#print axioms weighted_correction_support

end KM.Geometry
