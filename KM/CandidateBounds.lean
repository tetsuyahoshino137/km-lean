import KM.StrictCells

/-! Explicit finite coordinate bounds in `lem:isotopy` Step 4, 1257–1269.
The bound uses finite sums in place of maxima and a minimum positive coordinate;
this produces a possibly larger constant with exactly the required inequality. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace KM.Geometry

theorem rowDelta_abs_le {m k : ℕ} (e : Fin m → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (he : ∀ a, |e a| ≤ κ) (r : RowLabel m k) : |rowDelta e r| ≤ 2 * κ := by
  rcases r with c | (p | u)
  · simpa [rowDelta] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ
  · exact (abs_sub (e p.val.1) (e p.val.2)).trans (by linarith [he p.val.1, he p.val.2])
  · simpa [rowDelta] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ

def candidateCoordinateSlope {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (c : Fin (n + 1)) : ℝ :=
  ∑ i : Fin n, 2 * |(candidateMatrix G B)⁻¹ c i.succ|

theorem candidateCoordinateSlope_nonneg {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (c : Fin (n + 1)) :
    0 ≤ candidateCoordinateSlope G B c := by
  unfold candidateCoordinateSlope
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (by norm_num) (abs_nonneg _))

theorem affineCandidate_coordinate_difference {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e : Fin m → ℝ) (c : Fin (n + 1)) :
    affineCandidate G B e c - affineCandidate G B 0 c =
      ∑ i, (candidateMatrix G B)⁻¹ c i.succ * -rowDelta e (B i) := by
  simp only [affineCandidate, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_one]
  have hz : ∀ r : RowLabel m (n + 1), rowDelta (0 : Fin m → ℝ) r = 0 := by
    intro r
    rcases r with c | (p | u) <;> simp [rowDelta]
  simp only [hz, neg_zero, mul_zero, Finset.sum_const_zero, add_zero, add_sub_cancel_left]

theorem affineCandidate_coordinate_abs_bound {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e : Fin m → ℝ) (c : Fin (n + 1))
    {κ : ℝ} (hκ : 0 ≤ κ) (he : ∀ a, |e a| ≤ κ) :
    |affineCandidate G B e c - affineCandidate G B 0 c| ≤
      candidateCoordinateSlope G B c * κ := by
  rw [affineCandidate_coordinate_difference, candidateCoordinateSlope, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_neg]
  calc
    |(candidateMatrix G B)⁻¹ c i.succ| * |rowDelta e (B i)| ≤
      |(candidateMatrix G B)⁻¹ c i.succ| * (2 * κ) :=
        mul_le_mul_of_nonneg_left (rowDelta_abs_le e hκ he (B i)) (abs_nonneg _)
    _ = 2 * |(candidateMatrix G B)⁻¹ c i.succ| * κ := by ring

abbrev SimplexCandidate {m n : ℕ} (G : PayoffMatrix m (n + 1)) :=
  {B : NonsingularCandidate G // IsSimplexPoint (affineCandidate G B.val 0)}

def candidateRelativeSlope {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : SimplexCandidate G) (c : Fin (n + 1)) : ℝ :=
  if 0 < affineCandidate G B.val.val 0 c then
    candidateCoordinateSlope G B.val.val c / affineCandidate G B.val.val 0 c else 0

theorem candidateRelativeSlope_nonneg {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : SimplexCandidate G) (c : Fin (n + 1)) : 0 ≤ candidateRelativeSlope G B c := by
  unfold candidateRelativeSlope
  split_ifs with h
  · exact div_nonneg (candidateCoordinateSlope_nonneg G B.val.val c) h.le
  · exact le_rfl

def commonRelativeSlope {m n : ℕ} (G : PayoffMatrix m (n + 1)) : ℝ :=
  1 + ∑ B : SimplexCandidate G, ∑ c, candidateRelativeSlope G B c

theorem commonRelativeSlope_ge_one {m n : ℕ} (G : PayoffMatrix m (n + 1)) :
    1 ≤ commonRelativeSlope G := by
  have h : 0 ≤ ∑ B : SimplexCandidate G, ∑ c, candidateRelativeSlope G B c :=
    Finset.sum_nonneg (fun B _ => Finset.sum_nonneg (fun c _ => candidateRelativeSlope_nonneg G B c))
  dsimp [commonRelativeSlope]
  linarith

theorem candidateRelativeSlope_le_common {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : SimplexCandidate G) (c : Fin (n + 1)) :
    candidateRelativeSlope G B c ≤ commonRelativeSlope G := by
  have h₁ : candidateRelativeSlope G B c ≤ ∑ c', candidateRelativeSlope G B c' :=
    Finset.single_le_sum (fun c' _ => candidateRelativeSlope_nonneg G B c') (Finset.mem_univ c)
  have h₂ : (∑ c', candidateRelativeSlope G B c') ≤
      ∑ B' : SimplexCandidate G, ∑ c', candidateRelativeSlope G B' c' :=
    Finset.single_le_sum (fun B' _ => Finset.sum_nonneg
      (fun c' _ => candidateRelativeSlope_nonneg G B' c')) (Finset.mem_univ B)
  dsimp [commonRelativeSlope]
  linarith

/-- The coordinatewise relative estimate is derived from the actual inverse
formula and generic zero persistence. No Lipschitz or positivity bound is assumed. -/
theorem affineCandidate_relative_abs_bound {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) (B : SimplexCandidate G)
    (e : Fin m → ℝ) (c : Fin (n + 1)) {κ : ℝ} (hκ : 0 ≤ κ)
    (he : ∀ a, |e a| ≤ κ) :
    |affineCandidate G B.val.val e c - affineCandidate G B.val.val 0 c| ≤
      commonRelativeSlope G * κ * affineCandidate G B.val.val 0 c := by
  by_cases hp : 0 < affineCandidate G B.val.val 0 c
  · have hratio := candidateRelativeSlope_le_common G B c
    simp only [candidateRelativeSlope, if_pos hp] at hratio
    have hslope : candidateCoordinateSlope G B.val.val c ≤
        commonRelativeSlope G * affineCandidate G B.val.val 0 c :=
      (div_le_iff₀ hp).mp hratio
    have hb := affineCandidate_coordinate_abs_bound G B.val.val e c hκ he
    have ht := mul_le_mul_of_nonneg_right hslope hκ
    nlinarith
  · have hzero : affineCandidate G B.val.val 0 c = 0 := le_antisymm (not_lt.mp hp) (B.property.1 c)
    have hzero' : affineCandidate G B.val.val e c = 0 := by
      have h := candidateEvaluation_zero_persists hG B.val.val B.val.property (Sum.inl c)
      have hc : dotProduct (evaluatedRow G (Sum.inl c)) (affineCandidate G B.val.val 0) = 0 := by
        simpa [evaluatedRow, dotProduct] using hzero
      simpa [evaluatedRow, dotProduct] using h hc e
    simp [hzero, hzero']

#print axioms affineCandidate_relative_abs_bound

end KM.Geometry
