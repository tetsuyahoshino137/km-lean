import KM.GaussianCovariance
import KM.TaylorSecondUniform
import KM.HeatContinuity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The actual Gaussian heat generator from the actual uniformly continuous
bounded Hessian. The dominating function uses only the second Gaussian moment. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace KM.Analysis
open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def secondTaylorRemainder (d : ℕ) (f : Space d → F) (x h : Space d) : F :=
  f (x+h)-f x-fderiv ℝ f x h-(1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h

def scaledTaylorRemainder (d : ℕ) (ν : ℝ≥0) (f : Space d → F)
    (x : Space d) (t : ℝ≥0) (z : Space d) : F :=
  (t : ℝ)⁻¹ • secondTaylorRemainder d f x (-((ν : ℝ)*Real.sqrt (t : ℝ)) • z)

theorem scale_quadratic_bound (d : ℕ) (ν t : ℝ≥0) (z : Space d)
    {r : F} {C : ℝ} (hC : 0 ≤ C)
    (hr : ‖r‖ ≤ C*‖-((ν : ℝ)*Real.sqrt (t : ℝ)) • z‖^2) :
    ‖(t : ℝ)⁻¹ • r‖ ≤ C*(ν : ℝ)^2*‖z‖^2 := by
  by_cases ht : t = 0
  · simp [ht]; positivity
  have htpos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (t : ℝ)⁻¹ * (C*‖-((ν : ℝ)*Real.sqrt (t : ℝ)) • z‖^2) := by gcongr
    _ = C*(ν : ℝ)^2*‖z‖^2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),mul_pow,mul_pow,
        Real.sq_sqrt t.coe_nonneg]
      field_simp

theorem scaledTaylorRemainder_bound (d : ℕ) (ν : ℝ≥0) {f : Space d → F}
    (hf : ContDiff ℝ 2 f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x,‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x : Space d) (t : ℝ≥0) (z : Space d) :
    ‖scaledTaylorRemainder d ν f x t z‖ ≤ (2*M)*(ν : ℝ)^2*‖z‖^2 :=
  scale_quadratic_bound d ν t z (by positivity) (spatial_taylor_global_quadratic hf hM hb x _)

theorem scaledTaylorRemainder_tendsto (d : ℕ) (ν : ℝ≥0) {f : Space d → F}
    (hf : ContDiff ℝ 2 f) (huc : UniformContinuous (fderiv ℝ (fderiv ℝ f)))
    (x z : Space d) :
    Tendsto (fun t : ℝ≥0 => scaledTaylorRemainder d ν f x t z) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := (ν : ℝ)^2*‖z‖^2
  have hK : 0 ≤ K := by positivity
  obtain ⟨δ,hδ,hd⟩ := spatial_taylor_uniform_small hf huc (show 0 < ε/(K+1) by positivity)
  have hc : Continuous (fun t : ℝ≥0 => ‖-((ν : ℝ)*Real.sqrt (t : ℝ)) • z‖) := by fun_prop
  have hs : ∀ᶠ t : ℝ≥0 in 𝓝 0, ‖-((ν : ℝ)*Real.sqrt (t : ℝ)) • z‖ < δ := by
    simpa using hc.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa using hδ))
  filter_upwards [hs] with t ht
  rw [dist_zero_right]
  calc
    _ ≤ (ε/(K+1))*(ν : ℝ)^2*‖z‖^2 :=
      scale_quadratic_bound d ν t z (by positivity) (hd x _ ht)
    _ = ε*K/(K+1) := by dsimp [K]; ring
    _ < ε := by apply (div_lt_iff₀ (by positivity : 0 < K+1)).mpr; nlinarith

theorem scaledTaylorRemainder_continuous (d : ℕ) (ν t : ℝ≥0) {f : Space d → F}
    (hf : Continuous f) (x : Space d) : Continuous (scaledTaylorRemainder d ν f x t) := by
  unfold scaledTaylorRemainder secondTaylorRemainder
  fun_prop

/-- Dominated convergence is applied to the fixed, actual standard Gaussian. -/
theorem integral_scaledTaylorRemainder_tendsto (d : ℕ) (ν : ℝ≥0) {f : Space d → F}
    (hf : ContDiff ℝ 2 f) (huc : UniformContinuous (fderiv ℝ (fderiv ℝ f)))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x,‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x : Space d) :
    Tendsto (fun t : ℝ≥0 => ∫ z, scaledTaylorRemainder d ν f x t z ∂gaussianLaw d 1 1)
      (𝓝 0) (𝓝 0) := by
  have hh := tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianLaw d 1 1) (l := 𝓝 (0 : ℝ≥0))
    (F := fun t z => scaledTaylorRemainder d ν f x t z) (f := fun _ => (0 : F))
    (fun z => (2*M)*(ν : ℝ)^2*‖z‖^2)
    (Eventually.of_forall fun t => (scaledTaylorRemainder_continuous d ν t hf.continuous x).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun z => scaledTaylorRemainder_bound d ν hf hM hb x t z)
    ((gaussianLaw_integrable_norm_sq d 1 1).const_mul ((2*M)*(ν : ℝ)^2))
    (Eventually.of_forall fun z => scaledTaylorRemainder_tendsto d ν hf huc x z)
  simpa using hh


theorem secondTaylorRemainder_gaussian_integrable (d : ℕ) (ν t : ℝ≥0)
    (f : Space d →ᵇ F) (x : Space d) :
    Integrable (fun z => secondTaylorRemainder d f x (-z)) (gaussianLaw d ν t) := by
  simp only [secondTaylorRemainder,← sub_eq_add_neg,map_neg,ContinuousLinearMap.neg_apply,neg_neg]
  exact (((convolution_integrable (gaussianLaw d ν t) f x).sub (integrable_const (f x))).sub
    (gaussianLaw_integrable_linear d ν t (fderiv ℝ f x)).neg).sub
    ((gaussianLaw_integrable_bilinear d ν t (fderiv ℝ (fderiv ℝ f) x)).smul (1/2 : ℝ))

/-- Exact expectation identity, before taking any limit. -/
theorem gaussian_taylor_expectation (d : ℕ) (ν t : ℝ≥0) (f : Space d →ᵇ F) (x : Space d) :
    (∫ z,secondTaylorRemainder d f x (-z) ∂gaussianLaw d ν t) =
      probabilityConvolution (gaussianLaw d ν t) f x-f x-
        (((ν : ℝ)^2*(t : ℝ))/2) • traceBilinear d (fderiv ℝ (fderiv ℝ f) x) := by
  simp only [secondTaylorRemainder,← sub_eq_add_neg,map_neg,ContinuousLinearMap.neg_apply,neg_neg]
  have hi0 : Integrable (fun z => f (x-z)-f x) (gaussianLaw d ν t) :=
    (convolution_integrable (gaussianLaw d ν t) f x).sub (integrable_const (f x))
  have hil : Integrable (fun z => -(fderiv ℝ f x z)) (gaussianLaw d ν t) :=
    (gaussianLaw_integrable_linear d ν t (fderiv ℝ f x)).neg
  have hi1 : Integrable (fun z => f (x-z)-f x- -(fderiv ℝ f x z)) (gaussianLaw d ν t) := hi0.sub hil
  have hi2 : Integrable (fun z => (1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) x z z) (gaussianLaw d ν t) :=
    (gaussianLaw_integrable_bilinear d ν t (fderiv ℝ (fderiv ℝ f) x)).smul (1/2 : ℝ)
  rw [integral_sub hi1 hi2,integral_sub hi0 hil,
    integral_sub (convolution_integrable (gaussianLaw d ν t) f x) (integrable_const (f x)),
    integral_const,integral_neg,gaussianLaw_integral_linear,integral_smul,
    gaussianLaw_integral_bilinear]
  simp only [measureReal_univ_eq_one,one_smul,neg_zero,sub_zero,smul_smul]
  congr 2
  ring

theorem integral_scaledTaylorRemainder_eq (d : ℕ) (ν t : ℝ≥0)
    (f : Space d →ᵇ F) (x : Space d) :
    (∫ z,scaledTaylorRemainder d ν f x t z ∂gaussianLaw d 1 1) =
      (t : ℝ)⁻¹ • (probabilityConvolution (gaussianLaw d ν t) f x-f x-
        (((ν : ℝ)^2*(t : ℝ))/2) • traceBilinear d (fderiv ℝ (fderiv ℝ f) x)) := by
  have hs := gaussianLaw_integral_standard_scaling d ν t
    (fun z => secondTaylorRemainder d f x (-z))
    (secondTaylorRemainder_gaussian_integrable d ν t f x).aestronglyMeasurable
  simp only [neg_smul] at hs
  rw [← gaussian_taylor_expectation,hs,← integral_smul]
  simp only [scaledTaylorRemainder,neg_smul]

/-- The actual heat difference quotient converges to ν²/2 times the
actual Euclidean Laplacian. The limit is from strictly positive times. -/
theorem heat_generator_tendsto (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ F)
    (hf : ContDiff ℝ 2 (f : Space d → F))
    (huc : UniformContinuous (fderiv ℝ (fderiv ℝ f)))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x,‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x : Space d) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (probabilityConvolution (gaussianLaw d ν t) f x-f x))
      (𝓝[>] 0) (𝓝 (((ν : ℝ)^2/2) • InnerProductSpace.laplacian f x)) := by
  have hr := (integral_scaledTaylorRemainder_tendsto d ν hf huc hM hb x).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)))
  have ht : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have heq : (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (probabilityConvolution (gaussianLaw d ν t) f x-f x)) =ᶠ[𝓝[>] 0]
      fun t => (∫ z,scaledTaylorRemainder d ν f x t z ∂gaussianLaw d 1 1)+
        ((ν : ℝ)^2/2) • InnerProductSpace.laplacian f x := by
    filter_upwards [ht] with t ht
    rw [integral_scaledTaylorRemainder_eq]
    simp only [smul_sub,smul_smul,traceBilinear_fderiv_eq_laplacian]
    have ht' : (t : ℝ) ≠ 0 := ne_of_gt (NNReal.coe_pos.mpr ht)
    have he : (t : ℝ)⁻¹*((ν : ℝ)^2*(t : ℝ)/2) = (ν : ℝ)^2/2 := by field_simp
    rw [he,sub_add_cancel]
  simpa only [zero_add] using (hr.add_const _).congr' heq.symm


/-- Right differentiability at time zero, expressed in real time. -/
theorem heat_generator_hasDerivWithinAt (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ F)
    (hfun : UniformContinuous f) (hf : ContDiff ℝ 2 (f : Space d → F))
    (huc : UniformContinuous (fderiv ℝ (fderiv ℝ f)))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x,‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x : Space d) :
    HasDerivWithinAt (fun t : ℝ => probabilityConvolution (gaussianLaw d ν (Real.toNNReal t)) f x)
      (((ν : ℝ)^2/2) • InnerProductSpace.laplacian f x) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left]
  have hc : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ≥0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_real_toNNReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
      exact Real.toNNReal_pos.mpr ht
  have hgen := (heat_generator_tendsto d ν f hf huc hM hb x).comp hc
  have hz : probabilityConvolution (gaussianLaw d ν 0) f x = f x :=
    congrArg (fun q : Space d →ᵇ F => q x) (heatBCF_zero d ν f hfun)
  apply hgen.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
  simp only [Function.comp_apply,slope_def_module,sub_zero,Real.toNNReal_zero,hz,
    Real.coe_toNNReal t ht.le]

#print axioms integral_scaledTaylorRemainder_tendsto
#print axioms heat_generator_tendsto
#print axioms heat_generator_hasDerivWithinAt
end KM.Analysis
