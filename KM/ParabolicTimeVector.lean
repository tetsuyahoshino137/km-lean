import KM.MildClassical

/-! Quantitative bounds for the actual parabolic right-hand side, without
assuming that it is a derivative. MildClassical identifies it with the
actual derivative once spatial regularity is supplied. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal

local instance timeVectorHessianNorm (d : ℕ) :
    NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem boundedC1_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : BoundedC1 E) : (u.val.2 : E → E →L[ℝ] E) = fderiv ℝ u.val.1 := by
  funext x
  exact (u.property.2.2 x).fderiv.symm

def parabolicTimeVector (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u : BoundedC1 (Space d)) (x : Space d) : Space d :=
  ((ν : ℝ)^2/2) • traceBilinear d (fderiv ℝ u.val.2 x)+nonlinearMap f u x

theorem parabolicTimeVector_eq (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u : BoundedC1 (Space d)) (x : Space d) :
    parabolicTimeVector d ν f u x =
      ((ν : ℝ)^2/2) • InnerProductSpace.laplacian u.val.1 x + nonlinearMap f u x := by
  unfold parabolicTimeVector
  rw [boundedC1_gradient_eq_fderiv,traceBilinear_fderiv_eq_laplacian]

theorem parabolicTimeVector_bound (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u : BoundedC1 (Space d)) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ u.val.2 x‖ ≤ M) (x : Space d) :
    ‖parabolicTimeVector d ν f u x‖ ≤ ((ν : ℝ)^2/2)*(d : ℝ)*M+‖f‖*‖u.val.2‖ := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((traceBilinear_norm_le d _).trans
      (mul_le_mul_of_nonneg_left (hM x) (by positivity))) (by positivity)).trans_eq (by ring)
  · exact ((nonlinearMap f u).norm_coe_le_norm x).trans ((nonlinearMap_bound f u).trans_eq (mul_comm _ _))

theorem parabolicTimeVector_spatial_holder (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u : BoundedC1 (Space d)) {β Hm Hf : ℝ}
    (hHm : ∀ x y, ‖fderiv ℝ u.val.2 x-fderiv ℝ u.val.2 y‖ ≤ Hm*‖x-y‖^β)
    (hHf : ∀ x y, ‖nonlinearMap f u x-nonlinearMap f u y‖ ≤ Hf*‖x-y‖^β)
    (x y : Space d) :
    ‖parabolicTimeVector d ν f u x-parabolicTimeVector d ν f u y‖ ≤
      (((ν : ℝ)^2/2)*(d : ℝ)*Hm+Hf)*‖x-y‖^β := by
  have heq : parabolicTimeVector d ν f u x-parabolicTimeVector d ν f u y =
      ((ν : ℝ)^2/2) • (traceBilinear d (fderiv ℝ u.val.2 x)-traceBilinear d (fderiv ℝ u.val.2 y))+
      (nonlinearMap f u x-nonlinearMap f u y) := by
    unfold parabolicTimeVector
    rw [smul_sub]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have htr := (traceBilinear_difference_bound d (fderiv ℝ u.val.2 x) (fderiv ℝ u.val.2 y)).trans
    (mul_le_mul_of_nonneg_left (hHm x y) (by positivity))
  exact ((add_le_add (mul_le_mul_of_nonneg_left htr (by positivity)) (hHf x y))).trans_eq (by ring)

theorem parabolicTimeVector_increment (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u w : BoundedC1 (Space d)) {h β Hm Hf : ℝ}
    (hHm : ∀ x, ‖fderiv ℝ w.val.2 x-fderiv ℝ u.val.2 x‖ ≤ Hm*h^(β/2))
    (hHf : ‖nonlinearMap f w-nonlinearMap f u‖ ≤ Hf*h^(β/2)) (x : Space d) :
    ‖parabolicTimeVector d ν f w x-parabolicTimeVector d ν f u x‖ ≤
      (((ν : ℝ)^2/2)*(d : ℝ)*Hm+Hf)*h^(β/2) := by
  have heq : parabolicTimeVector d ν f w x-parabolicTimeVector d ν f u x =
      ((ν : ℝ)^2/2) • (traceBilinear d (fderiv ℝ w.val.2 x)-traceBilinear d (fderiv ℝ u.val.2 x))+
      (nonlinearMap f w x-nonlinearMap f u x) := by
    unfold parabolicTimeVector
    rw [smul_sub]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have htr := (traceBilinear_difference_bound d (fderiv ℝ w.val.2 x) (fderiv ℝ u.val.2 x)).trans
    (mul_le_mul_of_nonneg_left (hHm x) (by positivity))
  have hff : ‖nonlinearMap f w x-nonlinearMap f u x‖ ≤ Hf*h^(β/2) :=
    ((nonlinearMap f w-nonlinearMap f u).norm_coe_le_norm x).trans hHf
  exact ((add_le_add (mul_le_mul_of_nonneg_left htr (by positivity)) hff)).trans_eq (by ring)

#print axioms parabolicTimeVector_eq
#print axioms parabolicTimeVector_bound
#print axioms parabolicTimeVector_spatial_holder
#print axioms parabolicTimeVector_increment
end KM.Analysis
