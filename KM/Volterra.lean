import KM.SingularKernel

/-! The weakly singular convolution and integral Gronwall estimates used in
Step 2 of the parabolic appendix. These are analytic inequalities, not an
assumption that the as-yet unconstructed PDE solution satisfies them. -/
noncomputable section
namespace KM.Analysis
open MeasureTheory intervalIntegral Real Set
open scoped Topology

lemma complex_half_beta : Complex.betaIntegral (1/2) (1/2) = (Real.pi : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (1/2 : ℂ)) (t := (1/2 : ℂ)) (by norm_num) (by norm_num)
  have hg : Complex.Gamma (1/2) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
      Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  norm_num only [show (1/2 : ℂ)+1/2 = 1 by norm_num, Complex.Gamma_one, one_mul] at h
  rw [hg] at h
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le] at h
  exact h.symm

lemma half_cpow_eq_sqrt_inv {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (-(1/2 : ℂ)) = ((Real.sqrt x)⁻¹ : ℝ) := by
  have h := Complex.ofReal_cpow hx (-(1/2 : ℝ))
  rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow] at h
  simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using h.symm

theorem singular_sqrt_convolution_zero {t : ℝ} (ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹ * (Real.sqrt s)⁻¹) = Real.pi := by
  have h := Complex.betaIntegral_scaled (1/2) (1/2) ht
  norm_num only [show (1/2 : ℂ)+1/2-1 = 0 by norm_num, Complex.cpow_zero,
    one_mul, complex_half_beta] at h
  have heq : (∫ s in (0 : ℝ)..t, (s : ℂ)^(-(1/2 : ℂ)) *
      ((t : ℂ)-s)^(-(1/2 : ℂ))) =
      ((∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹ * (Real.sqrt s)⁻¹ : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.le] at hs
    dsimp only
    rw [half_cpow_eq_sqrt_inv hs.1, ← Complex.ofReal_sub,
      half_cpow_eq_sqrt_inv (sub_nonneg.mpr hs.2)]
    push_cast
    ring
  rw [heq] at h
  exact_mod_cast h

theorem singular_sqrt_convolution {r t : ℝ} (hrt : r < t) :
    (∫ s in r..t, (Real.sqrt (t-s))⁻¹ * (Real.sqrt (s-r))⁻¹) = Real.pi := by
  have h := singular_sqrt_convolution_zero (sub_pos.mpr hrt)
  have heq : (∫ s in r..t, (Real.sqrt (t-s))⁻¹ * (Real.sqrt (s-r))⁻¹) =
      ∫ s in (0 : ℝ)..(t-r), (Real.sqrt ((t-r)-s))⁻¹ * (Real.sqrt s)⁻¹ := by
    have hh := intervalIntegral.integral_comp_sub_right
      (a := r) (b := t) (fun s : ℝ => (Real.sqrt ((t-r)-s))⁻¹ * (Real.sqrt s)⁻¹) r
    rw [sub_self] at hh
    rw [← hh]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [show t-r-(s-r) = t-s by ring]
  exact heq.trans h

/-- Integral Gronwall for a nonnegative continuous function. -/
theorem integral_gronwall_continuous {L : ℝ → ℝ} (hc : Continuous L)
    {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hL : ∀ t ∈ Icc 0 T, 0 ≤ L t)
    (hbound : ∀ t ∈ Icc 0 T, L t ≤ a+b*(∫ s in (0 : ℝ)..t, L s)) :
    ∀ t ∈ Icc 0 T, L t ≤ a * Real.exp (b*t) := by
  let F : ℝ → ℝ := fun t => a+b*(∫ s in (0 : ℝ)..t, L s)
  have hFc : Continuous F := continuous_const.add
    (continuous_const.mul (continuous_primitive (fun x y => hc.intervalIntegrable x y) 0))
  have hFd (t : ℝ) : HasDerivAt F (b*L t) t := by
    exact ((integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul b).const_add a
  have hFn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ F t := by
    apply add_nonneg ha
    apply mul_nonneg hb
    exact integral_nonneg ht.1 (fun s hs => hL s ⟨hs.1,hs.2.trans ht.2⟩)
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := F) (f' := fun t => b*L t) (a := 0) (b := T) (δ := a) (K := b) (ε := 0)
    hFc.continuousOn (fun t _ => (hFd t).hasDerivWithinAt)
    (by simp [F, Real.norm_eq_abs, abs_of_nonneg ha])
    (fun t ht => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hb (hL t ⟨ht.1,ht.2.le⟩)),
        Real.norm_eq_abs,abs_of_nonneg (hFn t ⟨ht.1,ht.2.le⟩),add_zero]
      exact mul_le_mul_of_nonneg_left (hbound t ⟨ht.1,ht.2.le⟩) hb)
  intro t ht
  have h := hG t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (hFn t ht),gronwallBound_ε0,sub_zero] at h
  exact (hbound t ht).trans h

/-- No continuity outside the original time interval is required. Clamping
to that interval provides a genuine continuous extension used in the proof. -/
theorem integral_gronwall {L : ℝ → ℝ} {a b T : ℝ} (hc : ContinuousOn L (Icc 0 T))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hL : ∀ t ∈ Icc 0 T, 0 ≤ L t)
    (hbound : ∀ t ∈ Icc 0 T, L t ≤ a+b*(∫ s in (0 : ℝ)..t, L s)) :
    ∀ t ∈ Icc 0 T, L t ≤ a * Real.exp (b*t) := by
  let e : ℝ → ℝ := fun t => max 0 (min T t)
  have he (t : ℝ) : e t ∈ Icc 0 T :=
    ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) : e t = t := by
    simp only [e,min_eq_right ht.2,max_eq_right ht.1]
  have hce : Continuous (L ∘ e) := hc.comp_continuous (by dsimp [e]; fun_prop) he
  have hh := integral_gronwall_continuous hce ha hb hT
    (fun t ht => by simpa only [Function.comp_apply,heq t ht] using hL t ht)
    (fun t ht => by
      rw [Function.comp_apply,heq t ht]
      have hi : (∫ s in (0 : ℝ)..t, (L ∘ e) s) = ∫ s in (0 : ℝ)..t, L s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        rw [Function.comp_apply,heq s ⟨hs.1,hs.2.trans ht.2⟩]
      rw [hi]
      exact hbound t ht)
  intro t ht
  simpa only [Function.comp_apply,heq t ht] using hh t ht

#print axioms singular_sqrt_convolution
#print axioms integral_gronwall
end KM.Analysis
