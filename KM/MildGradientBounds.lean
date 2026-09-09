import KM.MildFixedPoint
import KM.VolterraIteration

/-! A priori estimates for the actual mild solution. The scalar Volterra
inequality is derived from the actual C1-valued Duhamel integral. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

theorem realCLM_intervalIntegral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {a b : ℝ} {g : ℝ → E} (hg : IntervalIntegrable g volume a b) :
    (∫ s in a..b,L (g s)) = L (∫ s in a..b,g s) :=
  L.intervalIntegral_comp_comm hg

def c1DerivativeCLM (d : ℕ) : BoundedC1 (Space d) →L[ℝ]
    (Space d →ᵇ (Space d →L[ℝ] Space d)) where
  toFun u := u.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.comp continuous_subtype_val

set_option maxHeartbeats 5000000 in
theorem duhamel_derivative_norm_le_lag (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (H : ℝ → ℝ) (hHc : Continuous H)
    (hFH : ∀ s, ‖F s‖ ≤ H s) {t : ℝ} (ht : 0 ≤ t) :
    ‖(duhamel d ν hν F hF t).val.2‖ ≤ (Real.sqrt (d : ℝ)/(ν : ℝ))*
      (∫ r in (0 : ℝ)..t, (Real.sqrt r)⁻¹*H (t-r)) := by
  have hI : IntervalIntegrable (fun r : ℝ =>
      (Real.sqrt (d : ℝ)/(ν : ℝ))*((Real.sqrt r)⁻¹*H (t-r))) volume 0 t :=
    ((invSqrt_intervalIntegrable ht).mul_continuousOn
    (hHc.comp (continuous_const.sub continuous_id)).continuousOn).const_mul
      (Real.sqrt (d : ℝ)/(ν : ℝ))
  change ‖c1DerivativeCLM d (∫ r in (0 : ℝ)..t,duhamelKernel d ν hν F hF t r)‖ ≤ _
  have hmap := realCLM_intervalIntegral
    (F := Space d →ᵇ (Space d →L[ℝ] Space d)) (c1DerivativeCLM d)
    (duhamel_intervalIntegrable d ν hν F hc hF hM ht)
  rw [← hmap, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _ hI
  apply ae_of_all
  intro r hr
  change ‖(duhamelKernel d ν hν F hF t r).val.2‖ ≤ _
  simp only [duhamelKernel,dif_pos hr.1]
  apply (positiveTimeHeatC1_derivative_norm_le d ν (Real.toNNReal r) hν
    (Real.toNNReal_pos.mpr hr.1) (F (t-r)) (hF (t-r))).trans
  rw [Real.coe_toNNReal r hr.1.le]
  calc
    _ ≤ Real.sqrt (d : ℝ)/((ν : ℝ)*Real.sqrt r)*H (t-r) :=
      mul_le_mul_of_nonneg_left (hFH (t-r)) (by positivity)
    _ = _ := by ring

theorem duhamel_value_norm_le_lag (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (H : ℝ → ℝ) (hHc : Continuous H)
    (hFH : ∀ s, ‖F s‖ ≤ H s) {t : ℝ} (ht : 0 ≤ t) :
    ‖(duhamel d ν hν F hF t).val.1‖ ≤ ∫ r in (0 : ℝ)..t, H (t-r) := by
  change ‖c1ValueCLM d (∫ r in (0 : ℝ)..t,duhamelKernel d ν hν F hF t r)‖ ≤ _
  rw [← (c1ValueCLM d).intervalIntegral_comp_comm
    (duhamel_intervalIntegrable d ν hν F hc hF hM ht)]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _
    ((hHc.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 t)
  apply ae_of_all
  intro r hr
  change ‖(duhamelKernel d ν hν F hF t r).val.1‖ ≤ _
  simp only [duhamelKernel,dif_pos hr.1]
  exact (convolutionBCF_norm_le _ _ (hF (t-r))).trans (hFH (t-r))

theorem duhamel_derivative_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (H : ℝ → ℝ) (hHc : Continuous H)
    (hFH : ∀ s, ‖F s‖ ≤ H s) {t : ℝ} (ht : 0 ≤ t) :
    ‖(duhamel d ν hν F hF t).val.2‖ ≤ (Real.sqrt (d : ℝ)/(ν : ℝ))*
      (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹*H s) := by
  have h := duhamel_derivative_norm_le_lag d ν hν F hc hF hM H hHc hFH ht
  have heq := intervalIntegral.integral_comp_sub_left
    (f := fun r : ℝ => (Real.sqrt r)⁻¹*H (t-r)) t (a := 0) (b := t)
  simp only [sub_self,sub_zero] at heq
  rw [← heq] at h
  simpa only [sub_sub_cancel] using h

theorem duhamel_value_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (H : ℝ → ℝ) (hHc : Continuous H)
    (hFH : ∀ s, ‖F s‖ ≤ H s) {t : ℝ} (ht : 0 ≤ t) :
    ‖(duhamel d ν hν F hF t).val.1‖ ≤ ∫ s in (0 : ℝ)..t, H s := by
  have h := duhamel_value_norm_le_lag d ν hν F hc hF hM H hHc hFH ht
  rw [intervalIntegral.integral_comp_sub_left H t] at h
  simpa only [sub_self,sub_zero] using h

/-- The actual derivative norm along the path, extended by endpoint projection. -/
def pathGradientNorm (d : ℕ) {T : ℝ} (hT : 0 ≤ T) (u : C1Path (E := Space d) T)
    (s : ℝ) : ℝ := ‖(u (Set.projIcc 0 T hT s)).val.2‖

def pathValueNorm (d : ℕ) {T : ℝ} (hT : 0 ≤ T) (u : C1Path (E := Space d) T)
    (s : ℝ) : ℝ := ‖(u (Set.projIcc 0 T hT s)).val.1‖

theorem pathGradientNorm_continuous (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) : Continuous (pathGradientNorm d hT u) := by
  unfold pathGradientNorm
  simp only [BoundedContinuousFunction.norm_def]
  exact ((c1DerivativeCLM d).continuous.comp (u.continuous.comp continuous_projIcc)).dist continuous_const

theorem pathValueNorm_continuous (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) : Continuous (pathValueNorm d hT u) :=
  ((c1ValueCLM d).continuous.comp (u.continuous.comp continuous_projIcc)).norm

@[simp] theorem pathGradientNorm_at_mem (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) (t : Set.Icc (0 : ℝ) T) :
    pathGradientNorm d hT u t.val = ‖(u t).val.2‖ := by
  unfold pathGradientNorm
  rw [Set.projIcc_of_mem hT t.property]

@[simp] theorem pathValueNorm_at_mem (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) (t : Set.Icc (0 : ℝ) T) :
    pathValueNorm d hT u t.val = ‖(u t).val.1‖ := by
  unfold pathValueNorm
  rw [Set.projIcc_of_mem hT t.property]

theorem extendedForcing_gradient_bound (d : ℕ) (f : Space d →ᵇ Space d)
    {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) (s : ℝ) :
    ‖extendedForcing d f hLip hT u s‖ ≤ ‖f‖*pathGradientNorm d hT u s := by
  exact (nonlinearMap_bound f (u (Set.projIcc 0 T hT s))).trans_eq (mul_comm _ _)

theorem nonlinearDuhamel_derivative_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) {t : ℝ} (ht : 0 ≤ t) :
    ‖(nonlinearDuhamel d ν hν f hLip hT u t).val.2‖ ≤
      (Real.sqrt (d : ℝ)/(ν : ℝ))*‖f‖*
        (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹*pathGradientNorm d hT u s) := by
  have h := duhamel_derivative_norm_le d ν hν _ (extendedForcing_continuous d f hLip hT u)
    (extendedForcing_uniformContinuous d f hLip hT u)
    (extendedForcing_bound d f hLip hT u) (fun s => ‖f‖*pathGradientNorm d hT u s)
    (continuous_const.mul (pathGradientNorm_continuous d hT u))
    (extendedForcing_gradient_bound d f hLip hT u) ht
  have heq : (fun s : ℝ => (Real.sqrt (t-s))⁻¹*(‖f‖*pathGradientNorm d hT u s)) =
      (fun s : ℝ => ‖f‖*((Real.sqrt (t-s))⁻¹*pathGradientNorm d hT u s)) := by
    funext s; ring
  rw [heq,intervalIntegral.integral_const_mul] at h
  simpa only [mul_assoc] using h

theorem nonlinearDuhamel_value_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) {t : ℝ} (ht : 0 ≤ t) :
    ‖(nonlinearDuhamel d ν hν f hLip hT u t).val.1‖ ≤
      ‖f‖*(∫ s in (0 : ℝ)..t, pathGradientNorm d hT u s) := by
  have h := duhamel_value_norm_le d ν hν _ (extendedForcing_continuous d f hLip hT u)
    (extendedForcing_uniformContinuous d f hLip hT u)
    (extendedForcing_bound d f hLip hT u) (fun s => ‖f‖*pathGradientNorm d hT u s)
    (continuous_const.mul (pathGradientNorm_continuous d hT u))
    (extendedForcing_gradient_bound d f hLip hT u) ht
  rw [intervalIntegral.integral_const_mul] at h
  exact h

/-- The source's weakly singular inequality, now proved for the actual
mild solution and its actual derivative norm. No PDE estimate is assumed. -/
theorem mildSolution_gradient_volterra (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    pathGradientNorm d hT u t ≤ ‖u0.val.2‖+(Real.sqrt (d : ℝ)/(ν : ℝ))*‖f‖*
      (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹*pathGradientNorm d hT u s) := by
  have hfix := (isMildSolution_iff_fixedPoint d ν hν f hLip hT u0 u).mp hu
  have heq := congrArg (fun w : C1Path (E := Space d) T => (w ⟨t,ht⟩).val.2) hfix.symm
  change (u ⟨t,ht⟩).val.2 = (heatC1 d ν (Real.toNNReal t) u0).val.2+
    (nonlinearDuhamel d ν hν f hLip hT u t).val.2 at heq
  rw [show pathGradientNorm d hT u t = ‖(u ⟨t,ht⟩).val.2‖ from
    pathGradientNorm_at_mem d hT u ⟨t,ht⟩,heq]
  have hn := norm_add_le ((heatC1 d ν (Real.toNNReal t) u0).val.2)
    ((nonlinearDuhamel d ν hν f hLip hT u t).val.2)
  apply hn.trans
  exact add_le_add (convolutionBCF_norm_le _ _ u0.property.2.1)
    (nonlinearDuhamel_derivative_norm_le d ν hν f hLip hT u ht.1)

theorem mildSolution_value_bound (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    pathValueNorm d hT u t ≤ ‖u0.val.1‖+‖f‖*(∫ s in (0 : ℝ)..t, pathGradientNorm d hT u s) := by
  have hfix := (isMildSolution_iff_fixedPoint d ν hν f hLip hT u0 u).mp hu
  have heq := congrArg (fun w : C1Path (E := Space d) T => (w ⟨t,ht⟩).val.1) hfix.symm
  change (u ⟨t,ht⟩).val.1 = (heatC1 d ν (Real.toNNReal t) u0).val.1+
    (nonlinearDuhamel d ν hν f hLip hT u t).val.1 at heq
  rw [show pathValueNorm d hT u t = ‖(u ⟨t,ht⟩).val.1‖ from
    pathValueNorm_at_mem d hT u ⟨t,ht⟩,heq]
  apply (norm_add_le _ _).trans
  exact add_le_add (convolutionBCF_norm_le _ _ u0.property.1)
    (nonlinearDuhamel_value_norm_le d ν hν f hLip hT u ht.1)

/-- The fixed continuation radius depends only on the actual initial datum
and fixed drift/diffusion, not on the existing time interval or path. -/
def mildDataRadius (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u0 : BoundedC1 (Space d)) : ℝ :=
  volterraC1Radius ‖u0.val.1‖ ‖f‖ ‖u0.val.2‖ ((Real.sqrt (d : ℝ)/(ν : ℝ))*‖f‖)

theorem mildDataRadius_pos (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u0 : BoundedC1 (Space d)) : 0 < mildDataRadius d ν f u0 :=
  volterraC1Radius_pos (by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg)
    (norm_nonneg _) (by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg) (by positivity)

theorem mildSolution_c1Norm_lt_dataRadius (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) (t : Set.Icc (0 : ℝ) T) :
    c1Norm (Space d) (u t) < mildDataRadius d ν f u0 := by
  have h := value_gradient_lt_fixed_radius_on (pathGradientNorm_continuous d hT u).continuousOn
    hT hT1 (norm_nonneg f) (norm_nonneg u0.val.2)
    (show 0 ≤ (Real.sqrt (d : ℝ)/(ν : ℝ))*‖f‖ by positivity)
    (fun s _ => by unfold pathGradientNorm; rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg)
    (mildSolution_gradient_volterra d ν hν f hLip hT u0 u hu)
    (mildSolution_value_bound d ν hν f hLip hT u0 u hu) t.val t.property
  rw [pathValueNorm_at_mem d hT u t,pathGradientNorm_at_mem d hT u t] at h
  exact h

theorem mildSolution_norm_lt_dataRadius (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) (t : Set.Icc (0 : ℝ) T) :
    ‖u t‖ < mildDataRadius d ν f u0 := by
  exact (norm_le_c1Norm (Space d) (u t)).trans_lt
    (mildSolution_c1Norm_lt_dataRadius d ν hν f hLip hT hT1 u0 u hu t)

#print axioms mildSolution_gradient_volterra
#print axioms mildSolution_c1Norm_lt_dataRadius
#print axioms duhamel_derivative_norm_le
#print axioms duhamel_value_norm_le
end KM.Analysis
