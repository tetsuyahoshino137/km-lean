import KM.OneStepConsistency
import KM.IndexedConsistency

/-! The actual one-step estimate on an arbitrary finite coordinate set,
including the player/action Sigma type, without transporting the noise tree. -/
noncomputable section
namespace KM.Analysis
local instance indexedStepDecidableEq (D : Type) : DecidableEq D := Classical.decEq D
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 500000

/-- The spatial Taylor expansion under the actual law conditional on every
past bit. The h² drift term is displayed before it is absorbed. -/
theorem conditional_spatial_taylor_bound_on (D : Type) [Fintype D] {N : ℕ}
    (t : NoisePrior.PrefixType D N)
    {f : EuclideanSpace ℝ D → F} (hf : ContDiff ℝ 2 f) {β H : ℝ} (hβ : 0 ≤ β) (hH : 0 ≤ H)
    (hholder : ∀ x y : EuclideanSpace ℝ D,
      ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y‖ ≤ H*‖x-y‖^β)
    (x b : EuclideanSpace ℝ D) {h ν B : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hν : 0 ≤ ν) (hB : 0 ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(NoiseMoments.prefixLaw t).mean
      (fun ω => f (x+NoiseMoments.displacement h ν b t ω))-
      (f x+h • fderiv ℝ f x b+
        (h^2/2) • fderiv ℝ (fderiv ℝ f) x b b+
        (ν^2*h/2) • traceBilinearOn D (fderiv ℝ (fderiv ℝ f) x))‖ ≤
      (H*(B+ν*Real.sqrt (Fintype.card D))^(2+β))*h^(1+β/2) := by
  classical
  have he := mean_spatial_noise_taylor_bound (NoiseMoments.prefixLaw t)
    hf hβ hH hholder x b (fun ω => NoiseMoments.noiseVector 1 1 ω t.1)
    hh hh1 hν hB hb (fun ω => (NoiseMoments.noiseVector_one_norm ω t.1).le)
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
  rw [NoiseMoments.displacement_linear_mean,
    NoiseMoments.displacement_bilinear_mean t ν h hh] at he
  change _ ≤ _ at he
  dsimp only [traceBilinearOn]
  convert he using 1 <;> congr 1 <;> module

/-- One-step consistency, with all analytic regularity inputs displayed.
The conditional law is fixed independently of v and the control. The
constants do not depend on the prefix, time, position or chosen bounded drift.
This is not an existence theorem for a PDE solution. -/
theorem conditional_one_step_consistency_on (D : Type) [Fintype D] {N : ℕ}
    (hist : NoisePrior.PrefixType D N)
    (v vt : ℝ → EuclideanSpace ℝ D → F) (t : ℝ) (x b : EuclideanSpace ℝ D)
    {h ν β B Hs Ht Hd Hm HM : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hν : 0 ≤ ν)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : 0 ≤ B) (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht)
    (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hb : ‖b‖ ≤ B) (hspace : ContDiff ℝ 2 (v (t+h)))
    (hholder : ∀ y z : EuclideanSpace ℝ D,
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
      (Ht+Hd*B+ν^2*(Fintype.card D : ℝ)*Hm/2+HM*B^2/2+
        Hs*(B+ν*Real.sqrt (Fintype.card D))^(2+β))*h^(1+β/2) := by
  classical
  let V₀ := v t x
  let V₁ := v (t+h) x
  let D₀ := fderiv ℝ (v t) x
  let D₁ := fderiv ℝ (v (t+h)) x
  let M₀ := fderiv ℝ (fderiv ℝ (v t)) x
  let M₁ := fderiv ℝ (fderiv ℝ (v (t+h))) x
  let W := (NoiseMoments.prefixLaw hist).mean
    (fun ω => v (t+h) (x+NoiseMoments.displacement h ν b hist ω))
  let e := W-(V₁+h • D₁ b+(h^2/2) • M₁ b b+(ν^2*h/2) • traceBilinearOn D M₁)
  have he : ‖e‖ ≤ (Hs*(B+ν*Real.sqrt (Fintype.card D))^(2+β))*h^(1+β/2) :=
    conditional_spatial_taylor_bound_on D hist hspace hβ hHs hholder x b hh.le hh1 hν hB hb
  have htime : ‖V₁-V₀-h • vt t x‖ ≤ Ht*h^(1+β/2) :=
    temporal_taylor_holder (fun r => v r x) (fun r => vt r x)
      hh.le (by positivity) hHt hderiv htHolder
  have hc := coefficient_change_remainder_bound_on D V₀ V₁ (vt t x) e D₀ D₁ M₀ M₁ b
    (ν := ν) hh hh1 (by positivity) (by linarith) hB hHd hHm hHM hb
    hHessian htime hfirst hsecond he
  have heq : V₁+h • D₁ b+(h^2/2) • M₁ b b+(ν^2*h/2) • traceBilinearOn D M₁+e = W := by
    dsimp only [e]
    abel
  rw [heq] at hc
  simpa only [V₀,D₀,M₀,W,traceBilinearOn_fderiv_eq_laplacian] using hc


/-- The state and drift may depend on the whole observed history.
Conditioning freezes both at that history; no Markov restriction is added. -/
theorem adapted_one_step_consistency_on (D : Type) [Fintype D] {N : ℕ}
    (hist : NoisePrior.PrefixType D N)
    (v vt : ℝ → EuclideanSpace ℝ D → F) (t : ℝ) (x b : NoisePrior.PrefixType D N → EuclideanSpace ℝ D)
    {h ν β B Hs Ht Hd Hm HM : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hν : 0 ≤ ν)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : 0 ≤ B) (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht)
    (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hb : ‖(b hist)‖ ≤ B) (hspace : ContDiff ℝ 2 (v (t+h)))
    (hholder : ∀ y z : EuclideanSpace ℝ D,
      ‖fderiv ℝ (fderiv ℝ (v (t+h))) y-fderiv ℝ (fderiv ℝ (v (t+h))) z‖ ≤
      Hs*‖y-z‖^β)
    (hderiv : ∀ u ∈ Set.Icc t (t+h),
      HasDerivWithinAt (fun r => v r (x hist)) (vt u (x hist)) (Set.Icc t (t+h)) u)
    (htHolder : ∀ u ∈ Set.Icc t (t+h), ‖vt u (x hist)-vt t (x hist)‖ ≤ Ht*|u-t|^(β/2))
    (hfirst : ‖fderiv ℝ (v (t+h)) (x hist)-fderiv ℝ (v t) (x hist)‖ ≤ Hd*h^(β/2))
    (hsecond : ‖fderiv ℝ (fderiv ℝ (v (t+h))) (x hist)-
      fderiv ℝ (fderiv ℝ (v t)) (x hist)‖ ≤ Hm*h^(β/2))
    (hHessian : ‖fderiv ℝ (fderiv ℝ (v (t+h))) (x hist)‖ ≤ HM) :
    ‖(NoiseMoments.prefixLaw hist).mean
      (fun ω => v (t+h) (x (NoisePrior.observe ω hist.1)+
        NoiseMoments.displacement h ν (b (NoisePrior.observe ω hist.1)) hist ω))-
      (v t (x hist)+h • (vt t (x hist)+fderiv ℝ (v t) (x hist) (b hist)+
        (ν^2/2) • InnerProductSpace.laplacian (v t) (x hist)))‖ ≤
      (Ht+Hd*B+ν^2*(Fintype.card D : ℝ)*Hm/2+HM*B^2/2+
        Hs*(B+ν*Real.sqrt (Fintype.card D))^(2+β))*h^(1+β/2) := by
  classical
  rw [NoiseMoments.prefixLaw_freeze_history hist
    (fun q ω => v (t+h) (x q+NoiseMoments.displacement h ν (b q) hist ω))]
  exact conditional_one_step_consistency_on D hist v vt t (x hist) (b hist)
    hh hh1 hν hβ hβ1 hB hHs hHt hHd hHm hHM hb hspace hholder
    hderiv htHolder hfirst hsecond hHessian

#print axioms adapted_one_step_consistency_on
#print axioms conditional_spatial_taylor_bound_on
#print axioms conditional_one_step_consistency_on
end KM.Analysis
