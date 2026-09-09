import KM.ParabolicTransport

/-! Reverse time and pull a forward solution back through an isometry.
Every derivative is actual, and both endpoints of [0,1] are preserved. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis.ParabolicTransport
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def backward (e : E ≃ₗᵢ[ℝ] F) (u : ℝ → F → F) (t : ℝ) : E → E :=
  pullback e e (u (1-t))

def backwardTimeDerivative (e : E ≃ₗᵢ[ℝ] F) (ut : ℝ → F → F) (t : ℝ) (x : E) : E :=
  -e.symm (ut (1-t) (e x))

theorem reverse_mem_unit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1-t ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]

theorem backward_terminal (e : E ≃ₗᵢ[ℝ] F) (u : ℝ → F → F) (V : E → E)
    (hi : ∀ z, u 0 (e z) = e (V z)) (z : E) : backward e u 1 z = V z := by
  simp only [backward,pullback,sub_self,hi,e.symm_apply_apply]

theorem backward_contDiff (e : E ≃ₗᵢ[ℝ] F) (u : ℝ → F → F)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (u t))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiff ℝ 2 (backward e u t) :=
  pullback_contDiff e e (hs (1-t) (reverse_mem_unit ht))

theorem backward_gradient_bound (e : E ≃ₗᵢ[ℝ] F) (u : ℝ → F → F) {L : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (u t) z‖ ≤ L)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : E) :
    ‖fderiv ℝ (backward e u t) z‖ ≤ L := by
  rw [backward,norm_fderiv_pullback]
  exact hb (1-t) (reverse_mem_unit ht) (e z)

theorem backward_hessian_bound (e : E ≃ₗᵢ[ℝ] F) (u : ℝ → F → F) {H : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (fderiv ℝ (u t)) z‖ ≤ H)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : E) :
    ‖fderiv ℝ (fderiv ℝ (backward e u t)) z‖ ≤ H := by
  rw [backward,norm_second_fderiv_pullback]
  exact hb (1-t) (reverse_mem_unit ht) (e z)

theorem backward_hessian_holder (e : E ≃ₗᵢ[ℝ] F) (u : ℝ → F → F) {H β : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖fderiv ℝ (fderiv ℝ (u t)) y-fderiv ℝ (fderiv ℝ (u t)) z‖ ≤ H*‖y-z‖^β)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y z : E) :
    ‖fderiv ℝ (fderiv ℝ (backward e u t)) y-
      fderiv ℝ (fderiv ℝ (backward e u t)) z‖ ≤ H*‖y-z‖^β := by
  rw [backward,norm_second_fderiv_pullback_sub]
  simpa only [← map_sub,e.norm_map] using hb (1-t) (reverse_mem_unit ht) (e y) (e z)

theorem backward_hasDerivWithinAt (e : E ≃ₗᵢ[ℝ] F) (u ut : ℝ → F → F)
    (hd : ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun r => u r z) (ut t z) (Set.Icc (0 : ℝ) 1) t)
    (z : E) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => backward e u r z) (backwardTimeDerivative e ut t z)
      (Set.Icc (0 : ℝ) 1) t := by
  have hrev := (hd (e z) (1-t) (reverse_mem_unit ht)).scomp t
    ((hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).const_sub 1)
    (fun r hr => reverse_mem_unit hr)
  have hp := e.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt t hrev
  simpa only [backward,pullback,backwardTimeDerivative,Function.comp_apply,
    neg_smul,one_smul,map_neg,ContinuousLinearEquiv.coe_coe] using hp

theorem reverse_time_distance (s t : ℝ) : |(1-s)-(1-t)| = |s-t| := by
  rw [show (1-s)-(1-t) = -(s-t) by ring,abs_neg]

theorem backward_timeDerivative_holder (e : E ≃ₗᵢ[ℝ] F) (ut : ℝ → F → F) {H γ : ℝ}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖ut s z-ut t z‖ ≤ H*|s-t|^γ)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : E) :
    ‖backwardTimeDerivative e ut s z-backwardTimeDerivative e ut t z‖ ≤ H*|s-t|^γ := by
  have he : backwardTimeDerivative e ut s z-backwardTimeDerivative e ut t z =
      -e.symm (ut (1-s) (e z)-ut (1-t) (e z)) := by
    simp only [backwardTimeDerivative,map_sub,neg_sub]
    abel
  rw [he,norm_neg,e.symm.norm_map]
  simpa only [reverse_time_distance] using
    hh (1-s) (reverse_mem_unit hs) (1-t) (reverse_mem_unit ht) (e z)

theorem backward_gradient_time_holder (e : E ≃ₗᵢ[ℝ] F) (u : ℝ → F → F) {H γ : ℝ}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (u s) z-fderiv ℝ (u t) z‖ ≤ H*|s-t|^γ)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : E) :
    ‖fderiv ℝ (backward e u s) z-fderiv ℝ (backward e u t) z‖ ≤ H*|s-t|^γ := by
  rw [backward,backward,norm_fderiv_pullback_sub]
  simpa only [reverse_time_distance] using
    hh (1-s) (reverse_mem_unit hs) (1-t) (reverse_mem_unit ht) (e z)

theorem backward_hessian_time_holder (e : E ≃ₗᵢ[ℝ] F) (u : ℝ → F → F) {H γ : ℝ}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (fderiv ℝ (u s)) z-fderiv ℝ (fderiv ℝ (u t)) z‖ ≤ H*|s-t|^γ)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : E) :
    ‖fderiv ℝ (fderiv ℝ (backward e u s)) z-
      fderiv ℝ (fderiv ℝ (backward e u t)) z‖ ≤ H*|s-t|^γ := by
  rw [backward,backward,norm_second_fderiv_pullback_sub]
  simpa only [reverse_time_distance] using
    hh (1-s) (reverse_mem_unit hs) (1-t) (reverse_mem_unit ht) (e z)

/-- The forward positive-sign parabolic equation becomes exactly the
backward equation used by finite-noise consistency. -/
theorem backward_pde (e : E ≃ₗᵢ[ℝ] F) (u ut : ℝ → F → F) (f : E → E) (ν : ℝ)
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ut t z = fderiv ℝ (u t) z (conjugateMap e f (u t z))+
        (ν^2/2) • InnerProductSpace.laplacian (u t) z)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : E) :
    backwardTimeDerivative e ut t z+
      fderiv ℝ (backward e u t) z (f (backward e u t z))+
      (ν^2/2) • InnerProductSpace.laplacian (backward e u t) z = 0 := by
  rw [backward,fderiv_pullback,laplacian_pullback,operatorPullback_apply]
  dsimp only [backwardTimeDerivative,backward,pullback]
  rw [hpde (1-t) (reverse_mem_unit ht) (e z),map_add,map_smul]
  dsimp only [conjugateMap]
  abel

end KM.Analysis.ParabolicTransport
