import Mathlib

/-! Second-order spatial Taylor control for the finite-noise consistency
step (source 1670–1683). The Hessian is an actual iterated Fréchet derivative.
No third derivative or Markov restriction is introduced. -/
noncomputable section
namespace KM.Analysis
open Set
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A second-order remainder estimate from a uniform modulus of the second
derivative along the unit segment. The numerical constant one suffices for
the paper's unspecified C. -/
theorem second_remainder_unit_bound (f f₁ f₂ : ℝ → F)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t)
    {C : ℝ} (hC : 0 ≤ C) (hmod : ∀ t ∈ Icc (0 : ℝ) 1, ‖f₂ t-f₂ 0‖ ≤ C) :
    ‖f 1-f 0-f₁ 0-(1/2 : ℝ) • f₂ 0‖ ≤ C := by
  let R₁ : ℝ → F := fun t => f₁ t-f₁ 0-t • f₂ 0
  have hR₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt R₁ (f₂ t-f₂ 0) t := by
    simpa only [R₁,one_smul] using
      ((hf₁ t ht).sub_const (f₁ 0)).sub ((hasDerivAt_id t).smul_const (f₂ 0))
  have hR₁0 : R₁ 0 = 0 := by simp [R₁]
  have hR₁bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖R₁ t‖ ≤ C := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hR₁ t ht).hasDerivWithinAt) hmod (convex_Icc (0 : ℝ) 1)
      (left_mem_Icc.mpr (by norm_num)) ht
    rw [hR₁0,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
    exact h.trans (by nlinarith [ht.2])
  let R : ℝ → F := fun t => f t-f 0-t • f₁ 0-(t^2/2) • f₂ 0
  have hR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt R (R₁ t) t := by
    have hp : HasDerivAt (fun s : ℝ => s^2/2) t t := by
      convert ((hasDerivAt_id t).pow 2).div_const 2 using 1 <;> simp only [id_eq] <;> ring
    simpa only [R,R₁,one_smul] using
      (((hf t ht).sub_const (f 0)).sub ((hasDerivAt_id t).smul_const (f₁ 0))).sub
        (hp.smul_const (f₂ 0))
  have hR0 : R 0 = 0 := by simp [R]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hR t ht).hasDerivWithinAt) hR₁bound (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
  simpa only [hR0,sub_zero,R,one_smul,one_pow,norm_one,mul_one] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial second-order Taylor estimate with a globally Hölder actual
Hessian. The bound is uniform in the base point and displacement. -/
theorem spatial_taylor_holder {f : E → F} (hf : ContDiff ℝ 2 f)
    {β H : ℝ} (hβ : 0 ≤ β) (hH : 0 ≤ H)
    (hholder : ∀ x y : E, ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y‖ ≤
      H*‖x-y‖^β) (x h : E) :
    ‖f (x+h)-f x-fderiv ℝ f x h-(1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h‖ ≤
      H*‖h‖^(2+β) := by
  by_cases hz : h = 0
  · subst h
    simp only [add_zero,map_zero,smul_zero,sub_self,sub_zero,norm_zero]
    positivity
  have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hz
  let D := fderiv ℝ f
  let M := fderiv ℝ D
  let c : ℝ → E := fun t => x+t • h
  let v : ℝ → F := fun t => f (c t)
  let v₁ : ℝ → F := fun t => D (c t) h
  let v₂ : ℝ → F := fun t => M (c t) h h
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hD : Differentiable ℝ D :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hc (t : ℝ) : HasDerivAt c h t := by
    simpa only [c,one_smul] using ((hasDerivAt_id t).smul_const h).const_add x
  have hv (t : ℝ) : HasDerivAt v (v₁ t) t :=
    (hd (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hv₁ (t : ℝ) : HasDerivAt v₁ (v₂ t) t := by
    simpa only [v₁,v₂,Function.comp_apply,map_zero,add_zero] using
      ((hD (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)).clm_apply (hasDerivAt_const t h)
  have hmod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖v₂ t-v₂ 0‖ ≤ H*‖h‖^(2+β) := by
    have hct : ‖c t-x‖ ≤ ‖h‖ := by
      simp only [c,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg h) ht.2
    have hM : ‖M (c t)-M x‖ ≤ H*‖h‖^β :=
      (hholder (c t) x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hct hβ) hH)
    have heq : v₂ t-v₂ 0 = ((M (c t)-M x) h) h := by
      simp only [v₂,c,zero_smul,add_zero,ContinuousLinearMap.sub_apply]
    rw [heq]
    calc
      _ ≤ ‖(M (c t)-M x) h‖*‖h‖ := ((M (c t)-M x) h).le_opNorm h
      _ ≤ (‖M (c t)-M x‖*‖h‖)*‖h‖ := by gcongr; exact (M (c t)-M x).le_opNorm h
      _ ≤ (H*‖h‖^β*‖h‖)*‖h‖ := by gcongr
      _ = H*‖h‖^(2+β) := by
        rw [Real.rpow_add hhpos,Real.rpow_two]
        ring
  have hr := second_remainder_unit_bound v v₁ v₂ (fun t _ => hv t) (fun t _ => hv₁ t)
    (by positivity : 0 ≤ H*‖h‖^(2+β)) hmod
  simpa only [v,v₁,v₂,c,D,M,zero_smul,one_smul,add_zero] using hr

/-- First-order temporal remainder using only the derivative's Hölder
modulus on the actual time segment, including either endpoint. -/
theorem temporal_taylor_holder (f f₁ : ℝ → F) {t h γ H : ℝ}
    (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hH : 0 ≤ H)
    (hf : ∀ s ∈ Icc t (t+h), HasDerivWithinAt f (f₁ s) (Icc t (t+h)) s)
    (hholder : ∀ s ∈ Icc t (t+h), ‖f₁ s-f₁ t‖ ≤ H*|s-t|^γ) :
    ‖f (t+h)-f t-h • f₁ t‖ ≤ H*h^(1+γ) := by
  by_cases hz : h = 0
  · subst h
    simp only [add_zero,zero_smul,sub_self,sub_zero,norm_zero]
    positivity
  have hp : 0 < h := lt_of_le_of_ne hh (Ne.symm hz)
  let R : ℝ → F := fun s => f s-(s-t) • f₁ t
  have hR (s : ℝ) (hs : s ∈ Icc t (t+h)) :
      HasDerivWithinAt R (f₁ s-f₁ t) (Icc t (t+h)) s := by
    simpa only [R,one_smul] using
      (hf s hs).sub (((hasDerivAt_id s).sub_const t).smul_const (f₁ t)).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Icc t (t+h)) : ‖f₁ s-f₁ t‖ ≤ H*h^γ :=
    (hholder s hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
        hγ) hH)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hR hb (convex_Icc t (t+h))
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  have heq : R (t+h)-R t = f (t+h)-f t-h • f₁ t := by
    simp only [R,add_sub_cancel_left,sub_self,zero_smul,sub_zero]
    abel
  rw [heq,add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg hh] at hm
  apply hm.trans_eq
  rw [Real.rpow_add hp,Real.rpow_one]
  ring

/-- The bounded fair-noise displacement has the correct parabolic scale.
The index ξ may be chosen on any history; the estimate is pointwise. -/
theorem noise_displacement_norm_le (b ξ : E) {h ν B M : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (hb : ‖b‖ ≤ B) (hξ : ‖ξ‖ ≤ M) :
    ‖h • b+(ν*Real.sqrt h) • ξ‖ ≤ (B+ν*M)*Real.sqrt h := by
  have hhroot : h ≤ Real.sqrt h := by
    have hs := Real.sq_sqrt hh
    have hr := Real.sqrt_nonneg h
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hh1)]
  calc
    _ ≤ ‖h • b‖+‖(ν*Real.sqrt h) • ξ‖ := norm_add_le _ _
    _ = h*‖b‖+(ν*Real.sqrt h)*‖ξ‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg hh,abs_of_nonneg (by positivity)]
    _ ≤ h*B+(ν*Real.sqrt h)*M := by gcongr
    _ ≤ Real.sqrt h*B+(ν*Real.sqrt h)*M := by gcongr
    _ = _ := by ring

/-- A spatial remainder of degree 2+β becomes h^(1+β/2), with
all constants fixed before the mesh h is chosen. -/
theorem parabolic_remainder_scale {δ : E} {h C H β : ℝ}
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hH : 0 ≤ H) (hβ : 0 ≤ β)
    (hδ : ‖δ‖ ≤ C*Real.sqrt h) :
    H*‖δ‖^(2+β) ≤ H*C^(2+β)*h^(1+β/2) := by
  have hp : 0 ≤ 2+β := by linarith
  calc
    _ ≤ H*(C*Real.sqrt h)^(2+β) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hδ hp) hH
    _ = H*C^(2+β)*h^(1+β/2) := by
      rw [Real.mul_rpow hC (Real.sqrt_nonneg h),Real.sqrt_eq_rpow,
        ← Real.rpow_mul hh]
      rw [show (1/2 : ℝ)*(2+β) = 1+β/2 by ring]
      ring

/-- The actual spatial Taylor remainder at a bounded finite-noise step,
uniform over the base point, drift, and realized noise value. -/
theorem spatial_noise_taylor_bound {f : E → F} (hf : ContDiff ℝ 2 f)
    {β H : ℝ} (hβ : 0 ≤ β) (hH : 0 ≤ H)
    (hholder : ∀ x y : E, ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y‖ ≤
      H*‖x-y‖^β) (x b ξ : E) {h ν B M : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (hb : ‖b‖ ≤ B) (hξ : ‖ξ‖ ≤ M) :
    let δ := h • b+(ν*Real.sqrt h) • ξ
    ‖f (x+δ)-f x-fderiv ℝ f x δ-(1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) x δ δ‖ ≤
      (H*(B+ν*M)^(2+β))*h^(1+β/2) := by
  dsimp only
  have hM : 0 ≤ M := (norm_nonneg ξ).trans hξ
  exact (spatial_taylor_holder hf hβ hH hholder x _).trans
    (parabolic_remainder_scale hh (by positivity) hH hβ
      (noise_displacement_norm_le b ξ hh hh1 hν hB hb hξ))

#print axioms second_remainder_unit_bound
#print axioms spatial_taylor_holder
#print axioms temporal_taylor_holder
#print axioms parabolic_remainder_scale
#print axioms spatial_noise_taylor_bound
end KM.Analysis
