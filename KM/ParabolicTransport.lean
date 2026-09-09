import KM.ParabolicData

/-! Isometric transport of actual derivatives and the actual Laplacian.
These are coordinate identities, independent of noise size and PDE existence. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis.ParabolicTransport
open scoped BigOperators ContDiff

variable {E E' G G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

def pullback (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G') (f : E' → G') : E → G :=
  fun x => q.symm (f (e x))

def operatorPullback (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G') :
    (E' →L[ℝ] G') ≃ₗᵢ[ℝ] (E →L[ℝ] G) :=
  { (e.symm.toContinuousLinearEquiv.arrowCongr q.symm.toContinuousLinearEquiv).toLinearEquiv with
    norm_map' := fun A => by
      change ‖q.symm.toLinearIsometry.toContinuousLinearMap.comp
        (A.comp e.toLinearIsometry.toContinuousLinearMap)‖ = ‖A‖
      rw [q.symm.toLinearIsometry.norm_toContinuousLinearMap_comp,
        A.opNorm_comp_linearIsometryEquiv e] }

@[simp] theorem operatorPullback_apply (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G')
    (A : E' →L[ℝ] G') (x : E) : operatorPullback e q A x = q.symm (A (e x)) := rfl

theorem pullback_contDiff (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G')
    {f : E' → G'} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (pullback e q f) :=
  q.symm.toContinuousLinearEquiv.contDiff.comp (hf.comp e.toContinuousLinearEquiv.contDiff)

/-- Isomorphic pre- and post-composition preserve even the zero convention
for fderiv at nondifferentiability points, so this identity is unconditional. -/
theorem fderiv_pullback (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G')
    (f : E' → G') (x : E) :
    fderiv ℝ (pullback e q f) x = operatorPullback e q (fderiv ℝ f (e x)) := by
  change fderiv ℝ (q.symm.toContinuousLinearEquiv ∘ (f ∘ e.toContinuousLinearEquiv)) x = _
  rw [q.symm.toContinuousLinearEquiv.comp_fderiv,e.toContinuousLinearEquiv.comp_right_fderiv]
  rfl

theorem norm_fderiv_pullback (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G')
    (f : E' → G') (x : E) :
    ‖fderiv ℝ (pullback e q f) x‖ = ‖fderiv ℝ f (e x)‖ := by
  rw [fderiv_pullback,(operatorPullback e q).norm_map]

def bilinearPullback (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G') :
    (E' →L[ℝ] E' →L[ℝ] G') ≃ₗᵢ[ℝ] (E →L[ℝ] E →L[ℝ] G) :=
  operatorPullback e (operatorPullback e q).symm

@[simp] theorem bilinearPullback_apply (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G')
    (A : E' →L[ℝ] E' →L[ℝ] G') (x y : E) :
    bilinearPullback e q A x y = q.symm (A (e x) (e y)) := rfl

theorem second_fderiv_pullback (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G')
    (f : E' → G') (x : E) :
    fderiv ℝ (fderiv ℝ (pullback e q f)) x =
      bilinearPullback e q (fderiv ℝ (fderiv ℝ f) (e x)) := by
  have he : fderiv ℝ (pullback e q f) =
      pullback e (operatorPullback e q).symm (fderiv ℝ f) := by
    funext y
    exact fderiv_pullback e q f y
  rw [he,fderiv_pullback]
  rfl

theorem norm_second_fderiv_pullback (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G')
    (f : E' → G') (x : E) :
    ‖fderiv ℝ (fderiv ℝ (pullback e q f)) x‖ = ‖fderiv ℝ (fderiv ℝ f) (e x)‖ := by
  rw [second_fderiv_pullback,(bilinearPullback e q).norm_map]

theorem norm_fderiv_pullback_sub (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G')
    (f g : E' → G') (x y : E) :
    ‖fderiv ℝ (pullback e q f) x-fderiv ℝ (pullback e q g) y‖ =
      ‖fderiv ℝ f (e x)-fderiv ℝ g (e y)‖ := by
  rw [fderiv_pullback,fderiv_pullback,← map_sub,(operatorPullback e q).norm_map]

theorem norm_second_fderiv_pullback_sub (e : E ≃ₗᵢ[ℝ] E') (q : G ≃ₗᵢ[ℝ] G')
    (f g : E' → G') (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (pullback e q f)) x-
      fderiv ℝ (fderiv ℝ (pullback e q g)) y‖ =
      ‖fderiv ℝ (fderiv ℝ f) (e x)-fderiv ℝ (fderiv ℝ g) (e y)‖ := by
  rw [second_fderiv_pullback,second_fderiv_pullback]
  exact (bilinearPullback e q).dist_map _ _

section InnerProduct
variable {U U' : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  [FiniteDimensional ℝ U] [FiniteDimensional ℝ U']

/-- The trace is computed in an orthonormal basis and its isometric image.
No alternative Laplacian operator or covariance assumption is introduced. -/
theorem laplacian_pullback (e : U ≃ₗᵢ[ℝ] U') (q : G ≃ₗᵢ[ℝ] G')
    (f : U' → G') (x : U) :
    InnerProductSpace.laplacian (pullback e q f) x =
      q.symm (InnerProductSpace.laplacian f (e x)) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (pullback e q f) (stdOrthonormalBasis ℝ U),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      f ((stdOrthonormalBasis ℝ U).map e)]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    second_fderiv_pullback,bilinearPullback_apply,OrthonormalBasis.map_apply,map_sum]

end InnerProduct
end KM.Analysis.ParabolicTransport
