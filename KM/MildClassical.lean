import KM.MildTimeDerivative
import KM.RightDerivativeRegularity

/-! Explicit conditional bridge from the actual spatial regularity of the
constructed mild solution to the classical PDE. Spatial hypotheses are not
claimed proved by this module; they are to be discharged by the independent
Duhamel regularity results. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace KM.Analysis
open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction

/-- The classical equation follows from actual spatial C² regularity and
continuity of its actual Hessian in time. This theorem is deliberately named
as a conditional bridge, rather than a completed PDE existence theorem. -/
theorem mildSolution_classical_within_of_spatial_regularity (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u)
    (hC2 : ∀ r, ContDiff ℝ 2 ((u r).val.1 : Space d → Space d))
    (hUC2 : ∀ r, UniformContinuous (fderiv ℝ (fderiv ℝ (u r).val.1)))
    (hB2 : ∀ r, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ (u r).val.1) x‖ ≤ M)
    (x : Space d)
    (hHtime : Continuous (fun r : Icc (0 : ℝ) T => fderiv ℝ (fderiv ℝ (u r).val.1) x))
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s : ℝ => (extendC1Path d hT u s).val.1 x)
      (((ν : ℝ)^2/2) • InnerProductSpace.laplacian (u t).val.1 x + nonlinearMap f (u t) x)
      (Icc (0 : ℝ) T) (t : ℝ) := by
  let Q : ℝ → Space d := fun s =>
    ((ν : ℝ)^2/2) • traceBilinear d (fderiv ℝ (fderiv ℝ (extendC1Path d hT u s).val.1) x) +
      nonlinearMap f (extendC1Path d hT u s) x
  have hH : Continuous (fun s : ℝ => fderiv ℝ (fderiv ℝ (extendC1Path d hT u s).val.1) x) :=
    hHtime.comp continuous_projIcc
  have htrace : Continuous (fun s : ℝ =>
      traceBilinear d (fderiv ℝ (fderiv ℝ (extendC1Path d hT u s).val.1) x)) := by
    unfold traceBilinear
    apply continuous_finset_sum
    intro j _
    exact (hH.clm_apply continuous_const).clm_apply continuous_const
  have hN : Continuous (fun s : ℝ => nonlinearMap f (extendC1Path d hT u s) x) :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      (extendedForcing_continuous d f hLip hT u)
  have hQ : Continuous Q := (continuous_const.smul htrace).add hN
  have hv : Continuous (fun s : ℝ => (extendC1Path d hT u s).val.1 x) :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      ((c1ValueCLM d).continuous.comp (extendC1Path_continuous d hT u))
  have hr (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      HasDerivWithinAt (fun r : ℝ => (extendC1Path d hT u r).val.1 x) (Q s) (Ici s) s := by
    let s' : Icc (0 : ℝ) T := ⟨s,hs.1.le,hs.2.le⟩
    obtain ⟨M,hM,hBM⟩ := hB2 s'
    have hh := mildSolution_hasDerivWithinAt_right d ν hν f hLip hT u0 u hu s' hs.2
      (hC2 s') (hUC2 s') hM hBM x
    simpa only [Q,extendC1Path,Set.projIcc_of_mem hT s'.property,
      traceBilinear_fderiv_eq_laplacian,s'] using hh
  have hd := hasDerivWithinAt_of_continuous_rightDerivative hv.continuousOn hQ hr t.property
  simpa only [Q,extendC1Path,Set.projIcc_of_mem hT t.property,
    traceBilinear_fderiv_eq_laplacian] using hd

/-- The interior version uses the genuine two-sided real-time derivative. -/
theorem mildSolution_classical_at_of_spatial_regularity (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u)
    (hC2 : ∀ r, ContDiff ℝ 2 ((u r).val.1 : Space d → Space d))
    (hUC2 : ∀ r, UniformContinuous (fderiv ℝ (fderiv ℝ (u r).val.1)))
    (hB2 : ∀ r, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ (u r).val.1) x‖ ≤ M)
    (x : Space d)
    (hHtime : Continuous (fun r : Icc (0 : ℝ) T => fderiv ℝ (fderiv ℝ (u r).val.1) x))
    (t : Icc (0 : ℝ) T) (ht0 : 0 < (t : ℝ)) (htT : (t : ℝ) < T) :
    HasDerivAt (fun s : ℝ => (extendC1Path d hT u s).val.1 x)
      (((ν : ℝ)^2/2) • InnerProductSpace.laplacian (u t).val.1 x + nonlinearMap f (u t) x)
      (t : ℝ) :=
  (mildSolution_classical_within_of_spatial_regularity d ν hν f hLip hT u0 u hu
    hC2 hUC2 hB2 x hHtime t).hasDerivAt (Icc_mem_nhds ht0 htT)

#print axioms mildSolution_classical_within_of_spatial_regularity
#print axioms mildSolution_classical_at_of_spatial_regularity
end KM.Analysis
