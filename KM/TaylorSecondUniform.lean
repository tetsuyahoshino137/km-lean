import KM.TaylorHolder

/-! Uniform second-order Taylor control for a bounded uniformly continuous
actual Hessian. This avoids introducing higher Gaussian moment hypotheses. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.Analysis
open Set
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Taylor remainder uses the actual Hessian's modulus on the segment. -/
theorem spatial_taylor_second_modulus {f : E → F} (hf : ContDiff ℝ 2 f)
    (x h : E) {C : ℝ} (hC : 0 ≤ C)
    (hmod : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x+s • h)-fderiv ℝ (fderiv ℝ f) x‖ ≤ C) :
    ‖f (x+h)-f x-fderiv ℝ f x h-(1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h‖ ≤ C*‖h‖^2 := by
  let D := fderiv ℝ f
  let M := fderiv ℝ D
  let c : ℝ → E := fun s => x+s • h
  let v : ℝ → F := fun s => f (c s)
  let v₁ : ℝ → F := fun s => D (c s) h
  let v₂ : ℝ → F := fun s => M (c s) h h
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hD : Differentiable ℝ D :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hc (s : ℝ) : HasDerivAt c h s := by
    simpa only [c,one_smul] using ((hasDerivAt_id s).smul_const h).const_add x
  have hv (s : ℝ) : HasDerivAt v (v₁ s) s :=
    (hd (c s)).hasFDerivAt.comp_hasDerivAt s (hc s)
  have hv₁ (s : ℝ) : HasDerivAt v₁ (v₂ s) s := by
    simpa only [v₁,v₂,Function.comp_apply,map_zero,add_zero] using
      ((hD (c s)).hasFDerivAt.comp_hasDerivAt s (hc s)).clm_apply (hasDerivAt_const s h)
  have hmod₂ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖v₂ s-v₂ 0‖ ≤ C*‖h‖^2 := by
    have heq : v₂ s-v₂ 0 = ((M (c s)-M x) h) h := by
      simp only [v₂,c,zero_smul,add_zero,ContinuousLinearMap.sub_apply]
    rw [heq]
    calc
      _ ≤ ‖(M (c s)-M x) h‖*‖h‖ := ((M (c s)-M x) h).le_opNorm h
      _ ≤ (‖M (c s)-M x‖*‖h‖)*‖h‖ := by gcongr; exact (M (c s)-M x).le_opNorm h
      _ ≤ (C*‖h‖)*‖h‖ := by gcongr; exact hmod s hs
      _ = _ := by ring
  have hr := second_remainder_unit_bound v v₁ v₂ (fun s _ => hv s) (fun s _ => hv₁ s)
    (by positivity : 0 ≤ C*‖h‖^2) hmod₂
  simpa only [v,v₁,v₂,c,D,M,zero_smul,one_smul,add_zero] using hr

/-- One delta works at every spatial base point, because the actual Hessian
is uniformly continuous on the whole space. -/
theorem spatial_taylor_uniform_small {f : E → F} (hf : ContDiff ℝ 2 f)
    (huc : UniformContinuous (fderiv ℝ (fderiv ℝ f))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x h : E, ‖h‖ < δ →
      ‖f (x+h)-f x-fderiv ℝ f x h-(1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h‖ ≤ ε*‖h‖^2 := by
  obtain ⟨δ,hδ,hd⟩ := (Metric.uniformContinuous_iff (f := fderiv ℝ (fderiv ℝ f))).mp huc ε hε
  refine ⟨δ,hδ,fun x h hh => spatial_taylor_second_modulus hf x h hε.le ?_⟩
  intro s hs
  apply le_of_lt
  change dist (fderiv ℝ (fderiv ℝ f) (x+s • h)) (fderiv ℝ (fderiv ℝ f) x) < ε
  apply hd
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg h) hs.2).trans_lt hh

/-- A globally bounded actual Hessian gives a global quadratic envelope,
suitable for dominated convergence against the actual Gaussian second moment. -/
theorem spatial_taylor_global_quadratic {f : E → F} (hf : ContDiff ℝ 2 f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x,‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x h : E) :
    ‖f (x+h)-f x-fderiv ℝ f x h-(1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h‖ ≤ (2*M)*‖h‖^2 := by
  apply spatial_taylor_second_modulus hf x h (by positivity)
  intro s _
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) (x+s • h)‖ + ‖fderiv ℝ (fderiv ℝ f) x‖ := norm_sub_le (fderiv ℝ (fderiv ℝ f) (x+s • h)) (fderiv ℝ (fderiv ℝ f) x)
    _ ≤ M + M := add_le_add (hb _) (hb _)
    _ = 2*M := by ring

#print axioms spatial_taylor_uniform_small
#print axioms spatial_taylor_global_quadratic
end KM.Analysis
