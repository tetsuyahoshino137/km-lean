import KM.MildGluing
import KM.HeatGenerator
import KM.DuhamelTime

/-! Restart identities and actual time derivatives of the constructed mild
solution. Spatial C² inputs are stated explicitly until discharged by the
independent spatial regularity construction. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
namespace KM.Analysis
open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction

theorem mildSolution_restart_c1 (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) (t : Icc (0 : ℝ) T)
    {h : ℝ} (hh : 0 ≤ h) (hth : (t : ℝ)+h ≤ T) :
    u ⟨(t : ℝ)+h,by constructor <;> linarith [t.property.1]⟩ =
      heatC1 d ν (Real.toNNReal h) (u t)+
        duhamel d ν hν (fun s => extendedForcing d f hLip hT u ((t : ℝ)+s))
          (fun s => extendedForcing_uniformContinuous d f hLip hT u ((t : ℝ)+s)) h := by
  rw [mildSolution_c1_eq d ν hν f hLip hT u0 u hu,
    mildSolution_c1_eq d ν hν f hLip hT u0 u hu t,
    heatC1_add,heatC1_semigroup]
  simp only [nonlinearDuhamel]
  rw [duhamel_restart d ν hν _ (extendedForcing_continuous d f hLip hT u)
    _ (extendedForcing_bound d f hLip hT u) t.property.1 hh]
  have heq : Real.toNNReal h+Real.toNNReal (t : ℝ) = Real.toNNReal ((t : ℝ)+h) := by
    apply NNReal.eq
    simp only [NNReal.coe_add,Real.coe_toNNReal _ hh,Real.coe_toNNReal _ t.property.1,
      Real.coe_toNNReal _ (add_nonneg t.property.1 hh)]
    ring
  rw [heq,add_assoc]


/-- A precise intermediate implication: if the actual spatial Hessian at the
restart time is bounded and uniformly continuous, the actual mild equation
has the claimed right time derivative. No time differentiability is assumed. -/
theorem mildSolution_hasDerivWithinAt_lag_zero (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) (t : Icc (0 : ℝ) T) (ht : (t : ℝ) < T)
    (hC2 : ContDiff ℝ 2 ((u t).val.1 : Space d → Space d))
    (hUC2 : UniformContinuous (fderiv ℝ (fderiv ℝ (u t).val.1)))
    {M : ℝ} (hM : 0 ≤ M) (hB2 : ∀ x, ‖fderiv ℝ (fderiv ℝ (u t).val.1) x‖ ≤ M)
    (x : Space d) :
    HasDerivWithinAt (fun h : ℝ => (extendC1Path d hT u ((t : ℝ)+h)).val.1 x)
      (((ν : ℝ)^2/2) • InnerProductSpace.laplacian (u t).val.1 x + nonlinearMap f (u t) x)
      (Ici 0) 0 := by
  let q := fun s => extendedForcing d f hLip hT u ((t : ℝ)+s)
  let hq := fun s => extendedForcing_uniformContinuous d f hLip hT u ((t : ℝ)+s)
  have hqc : Continuous q := (extendedForcing_continuous d f hLip hT u).comp
    (continuous_const.add continuous_id)
  have hqb : ∀ s, ‖q s‖ ≤ ‖forcingPath f hLip u‖ :=
    fun s => extendedForcing_bound d f hLip hT u ((t : ℝ)+s)
  have hv := duhamel_value_hasDerivWithinAt_zero d ν hν q hqc hq hqb
  have hp := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt 0 hv
  change HasDerivWithinAt (fun h => (duhamel d ν hν q hq h).val.1 x) (q 0 x) (Ici 0) 0 at hp
  have hq0 : q 0 = nonlinearMap f (u t) := by
    dsimp [q]; rw [add_zero,extendedForcing_at_mem]
  rw [hq0] at hp
  have hh := heat_generator_hasDerivWithinAt d ν (u t).val.1 (u t).property.1 hC2 hUC2 hM hB2 x
  apply (hh.add hp).congr_of_eventuallyEq_of_mem _ left_mem_Ici
  have hnear : ∀ᶠ h : ℝ in 𝓝[Ici 0] 0, h < T-(t : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr ht))
  filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ)) (a := 0),hnear] with h hh hht
  have hth : (t : ℝ)+h ≤ T := by linarith
  have hmem : (t : ℝ)+h ∈ Icc (0 : ℝ) T := ⟨add_nonneg t.property.1 hh,hth⟩
  have hr := mildSolution_restart_c1 d ν hν f hLip hT u0 u hu t hh hth
  have hrval := congrArg (fun v : BoundedC1 (Space d) => v.val.1 x) hr
  simpa only [extendC1Path,Set.projIcc_of_mem hT hmem,q,hq] using hrval

theorem mildSolution_hasDerivWithinAt_right (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) (t : Icc (0 : ℝ) T) (ht : (t : ℝ) < T)
    (hC2 : ContDiff ℝ 2 ((u t).val.1 : Space d → Space d))
    (hUC2 : UniformContinuous (fderiv ℝ (fderiv ℝ (u t).val.1)))
    {M : ℝ} (hM : 0 ≤ M) (hB2 : ∀ x, ‖fderiv ℝ (fderiv ℝ (u t).val.1) x‖ ≤ M)
    (x : Space d) :
    HasDerivWithinAt (fun s : ℝ => (extendC1Path d hT u s).val.1 x)
      (((ν : ℝ)^2/2) • InnerProductSpace.laplacian (u t).val.1 x + nonlinearMap f (u t) x)
      (Ici (t : ℝ)) (t : ℝ) := by
  have hg := mildSolution_hasDerivWithinAt_lag_zero d ν hν f hLip hT u0 u hu t ht hC2 hUC2 hM hB2 x
  have hh : HasDerivWithinAt (fun s : ℝ => s-(t : ℝ)) 1 (Ici (t : ℝ)) (t : ℝ) :=
    ((hasDerivAt_id (t : ℝ)).sub_const (t : ℝ)).hasDerivWithinAt
  have hm : MapsTo (fun s : ℝ => s-(t : ℝ)) (Ici (t : ℝ)) (Ici 0) :=
    by
      intro s hs
      change 0 ≤ s-(t : ℝ)
      exact sub_nonneg.mpr hs
  have hd := hg.scomp_of_eq (t : ℝ) hh hm (by simp)
  have heq (s : ℝ) : (t : ℝ)+(s-(t : ℝ)) = s := by ring
  simpa only [Function.comp_def,heq,one_smul] using hd

#print axioms mildSolution_restart_c1
#print axioms mildSolution_hasDerivWithinAt_right
end KM.Analysis
