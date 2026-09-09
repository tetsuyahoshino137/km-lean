import KM.HeatGenerator

/-! The heat generator convergence is uniform over the whole spatial domain.
The proof uses a scalar envelope on the fixed standard Gaussian space. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace KM.Analysis
open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- This quantifier order is uniform in the spatial point x. -/
theorem heat_generator_uniform (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ F)
    (hf : ContDiff ℝ 2 (f : Space d → F))
    (huc : UniformContinuous (fderiv ℝ (fderiv ℝ f)))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x,‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ x : Space d,
      ‖(t : ℝ)⁻¹ • (probabilityConvolution (gaussianLaw d ν t) f x-f x)-
        ((ν : ℝ)^2/2) • InnerProductSpace.laplacian f x‖ < ε := by
  let K : ℝ := (ν : ℝ)^2*(d : ℝ)
  let e : ℝ := ε/(4*(K+1))
  have hK : 0 ≤ K := by positivity
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ,hδ,hd⟩ := spatial_taylor_uniform_small hf huc he
  let env : ℝ≥0 → Space d → ℝ := fun t z =>
    if ‖-((ν : ℝ)*Real.sqrt (t : ℝ)) • z‖ < δ
    then e*(ν : ℝ)^2*‖z‖^2 else (2*M)*(ν : ℝ)^2*‖z‖^2
  have hm (t : ℝ≥0) : Measurable (env t) := by
    unfold env
    apply Measurable.ite
    · exact measurableSet_lt (by fun_prop) measurable_const
    · fun_prop
    · fun_prop
  have hen (t : ℝ≥0) (z : Space d) : 0 ≤ env t z := by
    dsimp [env]; split_ifs <;> positivity
  have heb (t : ℝ≥0) (z : Space d) :
      ‖env t z‖ ≤ (max e (2*M))*(ν : ℝ)^2*‖z‖^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hen t z)]
    dsimp [env]
    split_ifs
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
  have hlim (z : Space d) : Tendsto (fun t : ℝ≥0 => env t z) (𝓝 0)
      (𝓝 (e*(ν : ℝ)^2*‖z‖^2)) := by
    have hc : Continuous (fun t : ℝ≥0 => ‖-((ν : ℝ)*Real.sqrt (t : ℝ)) • z‖) := by fun_prop
    have hs : ∀ᶠ t : ℝ≥0 in 𝓝 0, ‖-((ν : ℝ)*Real.sqrt (t : ℝ)) • z‖ < δ := by
      simpa using hc.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa using hδ))
    apply tendsto_const_nhds.congr'
    filter_upwards [hs] with t ht
    exact (if_pos ht).symm
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianLaw d 1 1) (l := 𝓝 (0 : ℝ≥0)) (F := env)
    (f := fun z => e*(ν : ℝ)^2*‖z‖^2)
    (fun z => (max e (2*M))*(ν : ℝ)^2*‖z‖^2)
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun z => heb t z)
    ((gaussianLaw_integrable_norm_sq d 1 1).const_mul ((max e (2*M))*(ν : ℝ)^2))
    (Eventually.of_forall hlim)
  have hil : (∫ z,e*(ν : ℝ)^2*‖z‖^2 ∂gaussianLaw d 1 1) = e*K := by
    rw [integral_const_mul,gaussianLaw_second_moment]
    dsimp [K]
    norm_num
    ring
  rw [hil] at hi
  have heK : e*K < ε := by
    dsimp [e]
    have hp : 0 < 4*(K+1) := by positivity
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hp).mpr
    nlinarith
  have hs : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, (∫ z,env t z ∂gaussianLaw d 1 1) < ε :=
    nhdsWithin_le_nhds (hi.eventually (Iio_mem_nhds heK))
  filter_upwards [hs,self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)) (a := 0)] with t ht htpos x
  have hbound (z : Space d) : ‖scaledTaylorRemainder d ν f x t z‖ ≤ env t z := by
    dsimp [env]
    split_ifs with hz
    · exact scale_quadratic_bound d ν t z he.le (hd x _ hz)
    · exact scaledTaylorRemainder_bound d ν hf hM hb x t z
  have hei : Integrable (env t) (gaussianLaw d 1 1) :=
    ((gaussianLaw_integrable_norm_sq d 1 1).const_mul ((max e (2*M))*(ν : ℝ)^2)).mono'
      (hm t).aestronglyMeasurable (Eventually.of_forall (heb t))
  have hri : Integrable (scaledTaylorRemainder d ν f x t) (gaussianLaw d 1 1) :=
    hei.mono' (scaledTaylorRemainder_continuous d ν t hf.continuous x).aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hnorm := (norm_integral_le_integral_norm (scaledTaylorRemainder d ν f x t)).trans
    (integral_mono_ae hri.norm hei (Eventually.of_forall hbound))
  have heq : (∫ z,scaledTaylorRemainder d ν f x t z ∂gaussianLaw d 1 1) =
      (t : ℝ)⁻¹ • (probabilityConvolution (gaussianLaw d ν t) f x-f x)-
        ((ν : ℝ)^2/2) • InnerProductSpace.laplacian f x := by
    rw [integral_scaledTaylorRemainder_eq]
    simp only [smul_sub,smul_smul,traceBilinear_fderiv_eq_laplacian]
    have ht' : (t : ℝ) ≠ 0 := ne_of_gt (NNReal.coe_pos.mpr htpos)
    congr 2
    field_simp
  rw [heq] at hnorm
  exact hnorm.trans_lt ht

#print axioms heat_generator_uniform
end KM.Analysis
