import KM.Regularization

/-! Existence, uniqueness, projection characterization and global Euclidean
Lipschitz estimate of the regularized response, TeX lines 405–423. -/
noncomputable section
namespace KM.Regularization
open scoped BigOperators
variable {A : Type*} [Fintype A] [Nonempty A]

theorem regularized_max_exists (η : ℝ) (Y : A → ℝ) :
    ∃ x, Simplex x ∧ ∀ y, Simplex y → objective η Y y ≤ objective η Y x := by
  classical
  let a : A := Classical.choice inferInstance
  have hnonempty : (stdSimplex ℝ A).Nonempty := by
    refine ⟨fun b => if b = a then 1 else 0, ?_⟩
    constructor
    · intro b; dsimp only; split_ifs <;> norm_num
    · simp
  have hcont : Continuous (objective η Y) := by
    unfold objective
    fun_prop
  obtain ⟨x, hx, hmax⟩ := (isCompact_stdSimplex A).exists_isMaxOn hnonempty hcont.continuousOn
  exact ⟨x, hx, hmax⟩

def response (η : ℝ) (Y : A → ℝ) : A → ℝ :=
  Classical.choose (regularized_max_exists η Y)

theorem response_simplex (η : ℝ) (Y : A → ℝ) : Simplex (response η Y) :=
  (Classical.choose_spec (regularized_max_exists η Y)).1

theorem response_max (η : ℝ) (Y : A → ℝ) :
    ∀ y, Simplex y → objective η Y y ≤ objective η Y (response η Y) :=
  (Classical.choose_spec (regularized_max_exists η Y)).2

theorem support_iff_eq_response {η : ℝ} (hη : 0 < η) {Y x : A → ℝ}
    (hx : Simplex x) :
    supportMax x (fun a => Y a - 2*η*x a) ↔ x = response η Y := by
  constructor
  · intro h
    exact regularized_max_unique hη hx (response_simplex η Y)
      ((feedback_support_iff_regularized_max hη hx).mp h) (response_max η Y)
  · rintro rfl
    exact (feedback_support_iff_regularized_max hη (response_simplex η Y)).mpr
      (response_max η Y)

theorem completing_square {η : ℝ} (hη : 0 < η) (Y x : A → ℝ) :
    objective η Y x = -η * sqDistance x (fun a => Y a/(2*η)) +
      (∑ a, (Y a)^2)/(4*η) := by
  unfold objective sqDistance
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  field_simp
  <;> ring

/-- The unique maximizer is exactly the nearest simplex point to Y/(2η),
which is the defining property of Euclidean projection. -/
theorem response_is_projection {η : ℝ} (hη : 0 < η) (Y : A → ℝ)
    (y : A → ℝ) (hy : Simplex y) :
    sqDistance (response η Y) (fun a => Y a/(2*η)) ≤
      sqDistance y (fun a => Y a/(2*η)) := by
  have h := response_max η Y y hy
  rw [completing_square hη, completing_square hη] at h
  nlinarith

theorem response_strong_bound {η : ℝ} (hη : 0 < η) (Y W : A → ℝ) :
    2*η*sqDistance (response η Y) (response η W) ≤
      ∑ a, (response η Y a-response η W a)*(Y a-W a) := by
  let x := response η Y
  let z := response η W
  have hx := (VI_iff_regularized_max hη (response_simplex η Y)).mpr
    (response_max η Y) z (response_simplex η W)
  have hz := (VI_iff_regularized_max hη (response_simplex η W)).mpr
    (response_max η W) x (response_simplex η Y)
  have hid : (∑ a, (z a-x a)*(Y a-2*η*x a)) +
      (∑ a, (x a-z a)*(W a-2*η*z a)) =
      2*η*sqDistance x z - ∑ a, (x a-z a)*(Y a-W a) := by
    unfold sqDistance
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  change (∑ a, (z a-x a)*(Y a-2*η*x a)) ≤ 0 at hx
  change (∑ a, (x a-z a)*(W a-2*η*z a)) ≤ 0 at hz
  change 2*η*sqDistance x z ≤ ∑ a, (x a-z a)*(Y a-W a)
  linarith

/-- Global 1/(2η) Lipschitz estimate in the exact Euclidean norm,
written as square roots of coordinate square sums to avoid the sup norm
on Lean's plain function space A → ℝ. -/
theorem response_euclidean_lipschitz {η : ℝ} (hη : 0 < η) (Y W : A → ℝ) :
    Real.sqrt (sqDistance (response η Y) (response η W)) ≤
      Real.sqrt (sqDistance Y W)/(2*η) := by
  let Q := sqDistance (response η Y) (response η W)
  let S := sqDistance Y W
  let R := ∑ a, (response η Y a-response η W a)*(Y a-W a)
  have hQ : 0 ≤ Q := sqDistance_nonneg _ _
  have hS : 0 ≤ S := sqDistance_nonneg _ _
  have hstrong : 2*η*Q ≤ R := response_strong_bound hη Y W
  have hcs : R^2 ≤ Q*S := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => response η Y a-response η W a) (fun a => Y a-W a)
  have hbound : (2*η)^2*Q ≤ S := by
    by_cases hzero : Q = 0
    · simp [hzero, hS]
    · have hpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hzero)
      have hR : 0 ≤ R := le_trans (by positivity) hstrong
      have hsquare : (2*η*Q)^2 ≤ R^2 :=
        pow_le_pow_left₀ (by positivity) hstrong 2
      apply (mul_le_mul_left hpos).mp
      nlinarith only [hsquare, hcs]
  apply (le_div_iff₀ (show 0 < 2*η by positivity)).mpr
  have hqs := Real.sq_sqrt hQ
  have hss := Real.sq_sqrt hS
  have hqpos := Real.sqrt_nonneg Q
  have hspos := Real.sqrt_nonneg S
  change Real.sqrt Q * (2*η) ≤ Real.sqrt S
  have hsq : (Real.sqrt Q*(2*η))^2 ≤ (Real.sqrt S)^2 := by
    rw [mul_pow, hqs, hss]
    nlinarith only [hbound]
  exact (sq_le_sq₀ (by positivity) hspos).mp hsq

#print axioms support_iff_eq_response
#print axioms response_euclidean_lipschitz
end KM.Regularization
