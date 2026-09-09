import KM.GlobalMild

/-! Uniqueness on the full interval through an actual difference Volterra
inequality. This is uniqueness of the mild PDE solution, not game equilibria. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

theorem duhamel_sub (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F G : ℝ → Space d →ᵇ Space d) (hcF : Continuous F) (hcG : Continuous G)
    (hF : ∀ s,UniformContinuous (F s)) (hG : ∀ s,UniformContinuous (G s))
    {MF MG : ℝ} (hMF : ∀ s,‖F s‖ ≤ MF) (hMG : ∀ s,‖G s‖ ≤ MG) {t : ℝ} (ht : 0 ≤ t) :
    duhamel d ν hν F hF t-duhamel d ν hν G hG t =
      duhamel d ν hν (fun s => F s-G s) (fun s => (hF s).sub (hG s)) t := by
  unfold duhamel
  rw [← intervalIntegral.integral_sub
    (duhamel_intervalIntegrable d ν hν F hcF hF hMF ht)
    (duhamel_intervalIntegrable d ν hν G hcG hG hMG ht)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  unfold duhamelKernel
  split_ifs with hr
  · exact positiveTimeHeatC1_sub d ν (Real.toNNReal r) hν (Real.toNNReal_pos.mpr hr) _ _ _ _
  · exact sub_self _

/-- The ordinary integral is dominated by the inverse-square-root integral
on time intervals of length at most one. The endpoint itself is excluded a.e. -/
theorem integral_le_sqrtKernel_integral {H : ℝ → ℝ} (hc : Continuous H)
    (hH : ∀ s,0 ≤ H s) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ s in (0 : ℝ)..t,H s) ≤ ∫ s in (0 : ℝ)..t,(Real.sqrt (t-s))⁻¹*H s := by
  have hi : IntervalIntegrable (fun s => (Real.sqrt (t-s))⁻¹*H s) volume 0 t :=
    (sqrtKernel_intervalIntegrable ht).mul_continuousOn hc.continuousOn
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  apply integral_mono_ae (hc.intervalIntegrable 0 t).1 hi.1
  filter_upwards [ae_mem_Ioo_restrict_Ioc t] with s hs
  have hpos : 0 < Real.sqrt (t-s) := Real.sqrt_pos.mpr (sub_pos.mpr hs.2)
  have hsqrt : Real.sqrt (t-s) ≤ 1 := by
    apply (Real.sqrt_le_one).mpr
    linarith [hs.1]
  have hinv : 1 ≤ (Real.sqrt (t-s))⁻¹ := (one_le_inv₀ hpos).mpr hsqrt
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv (hH s)

/-- A variable forcing bound gives the scalar weakly singular norm bound
needed for a difference of two actual mild solutions. -/
theorem duhamel_norm_le_singular (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s,UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s,‖F s‖ ≤ M) (H : ℝ → ℝ) (hcH : Continuous H)
    (hFH : ∀ s,‖F s‖ ≤ H s) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖duhamel d ν hν F hF t‖ ≤ (1+Real.sqrt (d : ℝ)/(ν : ℝ))*
      (∫ s in (0 : ℝ)..t,(Real.sqrt (t-s))⁻¹*H s) := by
  have hH : ∀ s,0 ≤ H s := fun s => (norm_nonneg _).trans (hFH s)
  have hv := duhamel_value_norm_le d ν hν F hc hF hM H hcH hFH ht
  have hd := duhamel_derivative_norm_le d ν hν F hc hF hM H hcH hFH ht
  have hint := integral_le_sqrtKernel_integral hcH hH ht ht1
  calc
    _ ≤ c1Norm (Space d) (duhamel d ν hν F hF t) := norm_le_c1Norm _ _
    _ ≤ (∫ s in (0 : ℝ)..t,H s)+(Real.sqrt (d : ℝ)/(ν : ℝ))*
        (∫ s in (0 : ℝ)..t,(Real.sqrt (t-s))⁻¹*H s) := add_le_add hv hd
    _ ≤ (∫ s in (0 : ℝ)..t,(Real.sqrt (t-s))⁻¹*H s)+
        (Real.sqrt (d : ℝ)/(ν : ℝ))*(∫ s in (0 : ℝ)..t,(Real.sqrt (t-s))⁻¹*H s) :=
      add_le_add_right hint _
    _ = _ := by ring

def pathDistance (d : ℕ) {T : ℝ} (hT : 0 ≤ T) (u w : C1Path (E := Space d) T)
    (s : ℝ) : ℝ := dist (extendC1Path d hT u s) (extendC1Path d hT w s)

theorem pathDistance_continuous (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u w : C1Path (E := Space d) T) : Continuous (pathDistance d hT u w) :=
  (extendC1Path_continuous d hT u).dist (extendC1Path_continuous d hT w)

@[simp] theorem pathDistance_at_mem (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u w : C1Path (E := Space d) T) (t : Set.Icc (0 : ℝ) T) :
    pathDistance d hT u w t.val = dist (u t) (w t) := by
  simp only [pathDistance,extendC1Path_at_mem]

/-- The full-interval uniqueness estimate is derived from the actual
forcing difference, with only the actual reference solution's a priori bound. -/
theorem mildSolution_difference_volterra (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (u0 : BoundedC1 (Space d)) (u w : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) (hw : IsMildSolution d ν f hLip hT u0 w)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    pathDistance d hT u w t ≤
      ((1+Real.sqrt (d : ℝ)/(ν : ℝ))*(‖f‖+(L : ℝ)*mildDataRadius d ν f u0))*
      (∫ s in (0 : ℝ)..t,(Real.sqrt (t-s))⁻¹*pathDistance d hT u w s) := by
  let C := ‖f‖+(L : ℝ)*mildDataRadius d ν f u0
  let F := extendedForcing d f hLip hT u
  let G := extendedForcing d f hLip hT w
  have hcF : Continuous F := extendedForcing_continuous d f hLip hT u
  have hcG : Continuous G := extendedForcing_continuous d f hLip hT w
  have hF := extendedForcing_uniformContinuous d f hLip hT u
  have hG := extendedForcing_uniformContinuous d f hLip hT w
  have hbF := extendedForcing_bound d f hLip hT u
  have hbG := extendedForcing_bound d f hLip hT w
  have hbound (s : ℝ) : ‖F s-G s‖ ≤ C*pathDistance d hT u w s := by
    rw [← dist_eq_norm]
    apply nonlinearMap_dist_le f hLip
    exact (mildSolution_norm_lt_dataRadius d ν hν f hLip hT hT1 u0 w hw
      (Set.projIcc 0 T hT s)).le
  have hglobal (s : ℝ) : ‖F s-G s‖ ≤ ‖forcingPath f hLip u‖+‖forcingPath f hLip w‖ :=
    (norm_sub_le _ _).trans (add_le_add (hbF s) (hbG s))
  have h := duhamel_norm_le_singular d ν hν (fun s => F s-G s) (hcF.sub hcG)
    (fun s => (hF s).sub (hG s)) hglobal (fun s => C*pathDistance d hT u w s)
    (continuous_const.mul (pathDistance_continuous d hT u w)) hbound ht.1 (ht.2.trans hT1)
  have heq : (fun s : ℝ => (Real.sqrt (t-s))⁻¹*(C*pathDistance d hT u w s)) =
      (fun s : ℝ => C*((Real.sqrt (t-s))⁻¹*pathDistance d hT u w s)) := by
    funext s; ring
  rw [heq,intervalIntegral.integral_const_mul] at h
  have hd : u ⟨t,ht⟩-w ⟨t,ht⟩ = duhamel d ν hν (fun s => F s-G s)
      (fun s => (hF s).sub (hG s)) t := by
    rw [mildSolution_c1_eq d ν hν f hLip hT u0 u hu ⟨t,ht⟩,
      mildSolution_c1_eq d ν hν f hLip hT u0 w hw ⟨t,ht⟩,add_sub_add_left_eq_sub]
    exact duhamel_sub d ν hν F G hcF hcG hF hG hbF hbG ht.1
  rw [show pathDistance d hT u w t = dist (u ⟨t,ht⟩) (w ⟨t,ht⟩) from
    pathDistance_at_mem d hT u w ⟨t,ht⟩,dist_eq_norm,hd]
  simpa only [C,mul_assoc] using h

/-- Uniqueness throughout every existing interval up to time one in the
paper's full continuous bounded C1 mild class. -/
theorem mildSolution_unique_on (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (u0 : BoundedC1 (Space d)) (u w : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) (hw : IsMildSolution d ν f hLip hT u0 w) : u = w := by
  have hR := (mildDataRadius_pos d ν f u0).le
  have hb := singular_volterra_bound_on (pathDistance_continuous d hT u w).continuousOn
    hT hT1 (show (0 : ℝ) ≤ 0 from le_rfl)
    (show 0 ≤ (1+Real.sqrt (d : ℝ)/(ν : ℝ))*(‖f‖+(L : ℝ)*mildDataRadius d ν f u0) by positivity)
    (fun s _ => dist_nonneg)
    (fun t ht => by simpa only [zero_add] using
      mildSolution_difference_volterra d ν hν f hLip hT hT1 u0 u w hu hw t ht)
  apply ContinuousMap.ext
  intro t
  have h := hb t.val t.property
  rw [pathDistance_at_mem d hT u w t] at h
  apply dist_eq_zero.mp
  simp only [zero_mul] at h
  exact le_antisymm h dist_nonneg

/-- Full [0,1] existence and uniqueness for the actual forward mild equation. -/
theorem exists_unique_global_mildSolution (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    (u0 : BoundedC1 (Space d)) :
    ∃! u : C1Path (E := Space d) 1, IsMildSolution d ν f hLip (by norm_num) u0 u := by
  obtain ⟨u,hu,hu0,hbound⟩ := exists_global_mildSolution d ν hν f hLip u0
  exact ⟨u,hu,fun w hw => mildSolution_unique_on d ν hν f hLip (by norm_num) le_rfl u0 w u hw hu⟩

#print axioms mildSolution_unique_on
#print axioms exists_unique_global_mildSolution
#print axioms duhamel_norm_le_singular
end KM.Analysis
