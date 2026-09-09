import KM.HeatKernel

/-! The covariance contraction in the finite-noise Taylor expansion is the
actual Euclidean Laplacian, with its dimension-dependent norm bound. -/
noncomputable section
namespace KM.Analysis
open scoped BigOperators
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def traceBilinear (d : ℕ) (M : Space d →L[ℝ] Space d →L[ℝ] F) : F :=
  ∑ j : Fin d, M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)

theorem bilinear_norm_le (d : ℕ) (M : Space d →L[ℝ] Space d →L[ℝ] F) (x y : Space d) :
    ‖M x y‖ ≤ ‖M‖*‖x‖*‖y‖ :=
  ((M x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (M.le_opNorm x) (norm_nonneg y))

theorem traceBilinear_norm_le (d : ℕ) (M : Space d →L[ℝ] Space d →L[ℝ] F) :
    ‖traceBilinear d M‖ ≤ (d : ℝ)*‖M‖ := by
  calc
    _ ≤ ∑ j : Fin d, ‖M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, ‖M‖ := Finset.sum_le_sum fun j _ => by
      simpa only [EuclideanSpace.norm_single,norm_one,mul_one] using
        bilinear_norm_le d M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)
    _ = _ := by simp

@[simp] theorem traceBilinear_sub (d : ℕ) (M N : Space d →L[ℝ] Space d →L[ℝ] F) :
    traceBilinear d (M-N) = traceBilinear d M-traceBilinear d N := by
  simp [traceBilinear,ContinuousLinearMap.sub_apply,Finset.sum_sub_distrib]

theorem traceBilinear_difference_bound (d : ℕ) (M N : Space d →L[ℝ] Space d →L[ℝ] F) :
    ‖traceBilinear d M-traceBilinear d N‖ ≤ (d : ℝ)*‖M-N‖ := by
  rw [← traceBilinear_sub]
  exact traceBilinear_norm_le d (M-N)

/-- No choice of a nonstandard second-order operator is made: the trace of
the actual iterated Fréchet derivative equals Mathlib's Laplacian. -/
theorem traceBilinear_fderiv_eq_laplacian (d : ℕ) (f : Space d → F) (x : Space d) :
    traceBilinear d (fderiv ℝ (fderiv ℝ f) x) = InnerProductSpace.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [traceBilinear,iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]

#print axioms traceBilinear_fderiv_eq_laplacian
#print axioms traceBilinear_norm_le
end KM.Analysis
