import KM.ConsistencyAlgebra
import KM.FiniteExpectation
import KM.ConditionalNoiseExpansion

/-! Actual finite-expectation Taylor remainders. The final PDE consistency
connection is developed here; results below explicitly retain any analytic
regularity inputs and are not a proof of existence of the PDE solution. -/
noncomputable section
namespace KM.Analysis
variable {Ω : Type} [Fintype Ω]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform averaging of the proved spatial remainder under the actual
finite probability mass function. No moment or independence assumption is
needed until the displayed first and second moments are evaluated. -/
theorem mean_spatial_noise_taylor_bound (p : DiscreteProb Ω)
    {f : E → F} (hf : ContDiff ℝ 2 f) {β H : ℝ} (hβ : 0 ≤ β) (hH : 0 ≤ H)
    (hholder : ∀ x y : E, ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y‖ ≤
      H*‖x-y‖^β) (x b : E) (ξ : Ω → E) {h ν B M : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (hb : ‖b‖ ≤ B) (hξ : ∀ ω, ‖ξ ω‖ ≤ M) :
    let δ := fun ω => h • b+(ν*Real.sqrt h) • ξ ω
    ‖p.mean (fun ω => f (x+δ ω))-f x-p.mean (fun ω => fderiv ℝ f x (δ ω))-
      (1/2 : ℝ) • p.mean (fun ω => fderiv ℝ (fderiv ℝ f) x (δ ω) (δ ω))‖ ≤
      (H*(B+ν*M)^(2+β))*h^(1+β/2) := by
  dsimp only
  have hhmean := p.norm_mean_le
    (fun ω => f (x+(h • b+(ν*Real.sqrt h) • ξ ω))-f x-
      fderiv ℝ f x (h • b+(ν*Real.sqrt h) • ξ ω)-
      (1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) x (h • b+(ν*Real.sqrt h) • ξ ω)
        (h • b+(ν*Real.sqrt h) • ξ ω))
    (fun ω => spatial_noise_taylor_bound hf hβ hH hholder x b (ξ ω) hh hh1 hν hB hb (hξ ω))
  simpa only [DiscreteProb.mean_sub,DiscreteProb.mean_const,DiscreteProb.mean_smul] using hhmean

#print axioms mean_spatial_noise_taylor_bound

set_option maxHeartbeats 500000

/-- The spatial Taylor expansion under the actual law conditional on every
past bit. The h² drift term is displayed before it is absorbed. -/
theorem conditional_spatial_taylor_bound {d N : ℕ}
    (t : NoisePrior.PrefixType (Fin d) N)
    {f : Space d → F} (hf : ContDiff ℝ 2 f) {β H : ℝ} (hβ : 0 ≤ β) (hH : 0 ≤ H)
    (hholder : ∀ x y : Space d,
      ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y‖ ≤ H*‖x-y‖^β)
    (x b : Space d) {h ν B : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hν : 0 ≤ ν) (hB : 0 ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(NoiseMoments.prefixLaw t).mean
      (fun ω => f (x+NoiseMoments.displacement h ν b t ω))-
      (f x+h • fderiv ℝ f x b+
        (h^2/2) • fderiv ℝ (fderiv ℝ f) x b b+
        (ν^2*h/2) • traceBilinear d (fderiv ℝ (fderiv ℝ f) x))‖ ≤
      (H*(B+ν*Real.sqrt d)^(2+β))*h^(1+β/2) := by
  classical
  have he := mean_spatial_noise_taylor_bound (NoiseMoments.prefixLaw t)
    hf hβ hH hholder x b (fun ω => NoiseMoments.noiseVector 1 1 ω t.1)
    hh hh1 hν hB hb (fun ω => by
      simpa only [Fintype.card_fin] using (NoiseMoments.noiseVector_one_norm ω t.1).le)
  dsimp only at he
  have hδ : (fun ω => h • b+(ν*Real.sqrt h) • NoiseMoments.noiseVector 1 1 ω t.1) =
      NoiseMoments.displacement h ν b t := by
    funext ω
    exact congrArg (fun z => h • b+z)
      (NoiseMoments.noiseVector_eq_smul ν h ω t.1).symm
  change ‖(NoiseMoments.prefixLaw t).mean (fun ω => f (x+((fun ω =>
    h • b+(ν*Real.sqrt h) • NoiseMoments.noiseVector 1 1 ω t.1) ω)))-f x-
    (NoiseMoments.prefixLaw t).mean (fun ω => fderiv ℝ f x ((fun ω =>
    h • b+(ν*Real.sqrt h) • NoiseMoments.noiseVector 1 1 ω t.1) ω))-
    (1/2 : ℝ) • (NoiseMoments.prefixLaw t).mean (fun ω =>
    fderiv ℝ (fderiv ℝ f) x ((fun ω =>
    h • b+(ν*Real.sqrt h) • NoiseMoments.noiseVector 1 1 ω t.1) ω) ((fun ω =>
    h • b+(ν*Real.sqrt h) • NoiseMoments.noiseVector 1 1 ω t.1) ω))‖ ≤ _ at he
  rw [hδ] at he
  rw [NoiseMoments.displacement_linear_mean_fin,
    NoiseMoments.displacement_bilinear_mean_trace t ν h hh] at he
  convert he using 1 <;> congr 1 <;> module

/-- One-step consistency, with all analytic regularity inputs displayed.
The conditional law is fixed independently of v and the control. The
constants do not depend on the prefix, time, position or chosen bounded drift.
This is not an existence theorem for a PDE solution. -/
theorem conditional_one_step_consistency {d N : ℕ}
    (hist : NoisePrior.PrefixType (Fin d) N)
    (v vt : ℝ → Space d → F) (t : ℝ) (x b : Space d)
    {h ν β B Hs Ht Hd Hm HM : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hν : 0 ≤ ν)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : 0 ≤ B) (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht)
    (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hb : ‖b‖ ≤ B) (hspace : ContDiff ℝ 2 (v (t+h)))
    (hholder : ∀ y z : Space d,
      ‖fderiv ℝ (fderiv ℝ (v (t+h))) y-fderiv ℝ (fderiv ℝ (v (t+h))) z‖ ≤
      Hs*‖y-z‖^β)
    (hderiv : ∀ u ∈ Set.Icc t (t+h),
      HasDerivWithinAt (fun r => v r x) (vt u x) (Set.Icc t (t+h)) u)
    (htHolder : ∀ u ∈ Set.Icc t (t+h), ‖vt u x-vt t x‖ ≤ Ht*|u-t|^(β/2))
    (hfirst : ‖fderiv ℝ (v (t+h)) x-fderiv ℝ (v t) x‖ ≤ Hd*h^(β/2))
    (hsecond : ‖fderiv ℝ (fderiv ℝ (v (t+h))) x-
      fderiv ℝ (fderiv ℝ (v t)) x‖ ≤ Hm*h^(β/2))
    (hHessian : ‖fderiv ℝ (fderiv ℝ (v (t+h))) x‖ ≤ HM) :
    ‖(NoiseMoments.prefixLaw hist).mean
      (fun ω => v (t+h) (x+NoiseMoments.displacement h ν b hist ω))-
      (v t x+h • (vt t x+fderiv ℝ (v t) x b+
        (ν^2/2) • InnerProductSpace.laplacian (v t) x))‖ ≤
      (Ht+Hd*B+ν^2*(d : ℝ)*Hm/2+HM*B^2/2+
        Hs*(B+ν*Real.sqrt d)^(2+β))*h^(1+β/2) := by
  classical
  let V₀ := v t x
  let V₁ := v (t+h) x
  let D₀ := fderiv ℝ (v t) x
  let D₁ := fderiv ℝ (v (t+h)) x
  let M₀ := fderiv ℝ (fderiv ℝ (v t)) x
  let M₁ := fderiv ℝ (fderiv ℝ (v (t+h))) x
  let W := (NoiseMoments.prefixLaw hist).mean
    (fun ω => v (t+h) (x+NoiseMoments.displacement h ν b hist ω))
  let e := W-(V₁+h • D₁ b+(h^2/2) • M₁ b b+(ν^2*h/2) • traceBilinear d M₁)
  have he : ‖e‖ ≤ (Hs*(B+ν*Real.sqrt d)^(2+β))*h^(1+β/2) :=
    conditional_spatial_taylor_bound hist hspace hβ hHs hholder x b hh.le hh1 hν hB hb
  have htime : ‖V₁-V₀-h • vt t x‖ ≤ Ht*h^(1+β/2) :=
    temporal_taylor_holder (fun r => v r x) (fun r => vt r x)
      hh.le (by positivity) hHt hderiv htHolder
  have hc := coefficient_change_remainder_bound d V₀ V₁ (vt t x) e D₀ D₁ M₀ M₁ b
    (ν := ν) hh hh1 (by positivity) (by linarith) hB hHd hHm hHM hb
    hHessian htime hfirst hsecond he
  have heq : V₁+h • D₁ b+(h^2/2) • M₁ b b+(ν^2*h/2) • traceBilinear d M₁+e = W := by
    dsimp only [e]
    abel
  rw [heq] at hc
  simpa only [V₀,D₀,M₀,W,traceBilinear_fderiv_eq_laplacian] using hc

#print axioms conditional_spatial_taylor_bound
#print axioms conditional_one_step_consistency
end KM.Analysis
