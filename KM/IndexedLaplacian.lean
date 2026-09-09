import KM.LaplacianTrace

/-! The covariance contraction in the finite-noise Taylor expansion is the
actual Euclidean Laplacian, with its dimension-dependent norm bound. -/
noncomputable section
namespace KM.Analysis
open scoped BigOperators
local instance indexedTraceDecidableEq (D : Type) : DecidableEq D := Classical.decEq D
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def traceBilinearOn (D : Type) [Fintype D] (M : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F) : F :=
  ∑ j : D, M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)

theorem bilinear_norm_le_on (D : Type) [Fintype D] (M : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F) (x y : EuclideanSpace ℝ D) :
    ‖M x y‖ ≤ ‖M‖*‖x‖*‖y‖ :=
  ((M x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (M.le_opNorm x) (norm_nonneg y))

theorem traceBilinearOn_norm_le (D : Type) [Fintype D] (M : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F) :
    ‖traceBilinearOn D M‖ ≤ (Fintype.card D : ℝ)*‖M‖ := by
  calc
    _ ≤ ∑ j : D, ‖M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : D, ‖M‖ := Finset.sum_le_sum fun j _ => by
      simpa only [EuclideanSpace.norm_single,norm_one,mul_one] using
        bilinear_norm_le_on D M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)
    _ = _ := by simp

@[simp] theorem traceBilinearOn_sub (D : Type) [Fintype D] (M N : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F) :
    traceBilinearOn D (M-N) = traceBilinearOn D M-traceBilinearOn D N := by
  simp [traceBilinearOn,ContinuousLinearMap.sub_apply,Finset.sum_sub_distrib]

theorem traceBilinearOn_difference_bound (D : Type) [Fintype D] (M N : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F) :
    ‖traceBilinearOn D M-traceBilinearOn D N‖ ≤ (Fintype.card D : ℝ)*‖M-N‖ := by
  rw [← traceBilinearOn_sub]
  exact traceBilinearOn_norm_le D (M-N)

/-- No choice of a nonstandard second-order operator is made: the trace of
the actual iterated Fréchet derivative equals Mathlib's Laplacian. -/
theorem traceBilinearOn_fderiv_eq_laplacian (D : Type) [Fintype D] (f : EuclideanSpace ℝ D → F) (x : EuclideanSpace ℝ D) :
    traceBilinearOn D (fderiv ℝ (fderiv ℝ f) x) = InnerProductSpace.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun D ℝ)]
  simp only [traceBilinearOn,iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]

#print axioms traceBilinearOn_fderiv_eq_laplacian
#print axioms traceBilinearOn_norm_le
end KM.Analysis
