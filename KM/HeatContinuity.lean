import KM.GaussianMoments

/-! Strong continuity at time zero in the uniform norm, and in the actual
bounded uniformly C1 space. No derivative of the Gaussian kernel is used. -/
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace KM.Analysis
open MeasureTheory Filter
open scoped BoundedContinuousFunction Topology NNReal

section Envelope
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Uniform continuity near zero and boundedness away from zero give one
global quadratic envelope, uniformly in the spatial base point x. -/
theorem uniformContinuous_quadratic_envelope (f : E →ᵇ F) (hf : UniformContinuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z : E,
      ‖f (x-z)-f x‖ ≤ ε+(2*‖f‖/δ^2)*‖z‖^2 := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  have hf0 : 0 ≤ ‖f‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  refine ⟨δ,hδ,fun x z => ?_⟩
  have hcoef : 0 ≤ 2*‖f‖/δ^2 := div_nonneg (by positivity) (sq_nonneg δ)
  by_cases hz : ‖z‖ < δ
  · have hdist : dist (x-z) x < δ := by simpa only [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hz
    have hsmall : ‖f (x-z)-f x‖ < ε := by simpa only [dist_eq_norm] using hd hdist
    exact hsmall.le.trans (le_add_of_nonneg_right (mul_nonneg hcoef (sq_nonneg _)))
  · have hsq : δ^2 ≤ ‖z‖^2 := by
      have hz' : δ ≤ ‖z‖ := le_of_not_gt hz
      nlinarith [norm_nonneg z]
    have hlarge : 2*‖f‖ ≤ (2*‖f‖/δ^2)*‖z‖^2 := by
      calc
        2*‖f‖ = (2*‖f‖/δ^2)*δ^2 := (div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hδ))).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq hcoef
    have hnorm : ‖f (x-z)-f x‖ ≤ 2*‖f‖ := by
      simpa only [dist_eq_norm] using f.dist_le_two_norm (x-z) x
    exact hnorm.trans (hlarge.trans (le_add_of_nonneg_left hε.le))
end Envelope

section Gaussian
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A uniform envelope integrates to a uniform bound under the actual
Gaussian law, with the exact second moment d ν² t. -/
theorem gaussian_convolution_envelope_bound (d : ℕ) (ν t : ℝ≥0)
    (f : Space d →ᵇ F) (hf : UniformContinuous f) {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (henv : ∀ x z : Space d, ‖f (x-z)-f x‖ ≤ ε+C*‖z‖^2) :
    ‖convolutionBCF (gaussianLaw d ν t) f hf-f‖ ≤ ε+C*(d*(ν : ℝ)^2*(t : ℝ)) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  change ‖probabilityConvolution (gaussianLaw d ν t) f x-f x‖ ≤ _
  have heq : probabilityConvolution (gaussianLaw d ν t) f x-f x =
      ∫ z : Space d, f (x-z)-f x ∂gaussianLaw d ν t := by
    rw [integral_sub (convolution_integrable _ f x) (integrable_const _)]
    simp only [probabilityConvolution, integral_const, measureReal_univ_eq_one, one_smul]
  rw [heq]
  have hquad := gaussianLaw_integrable_norm_sq d ν t
  have hi : Integrable (fun z : Space d => ε+C*‖z‖^2) (gaussianLaw d ν t) :=
    (integrable_const ε).add (hquad.const_mul C)
  calc
    _ ≤ ∫ z : Space d, ε+C*‖z‖^2 ∂gaussianLaw d ν t :=
      norm_integral_le_of_norm_le hi (Eventually.of_forall (henv x))
    _ = ε+C*(d*(ν : ℝ)^2*(t : ℝ)) := by
      rw [integral_add (integrable_const ε) (hquad.const_mul C), integral_const_mul,
        gaussianLaw_second_moment]
      simp

/-- The Gaussian heat operator tends to the identity in the actual uniform
norm on bounded uniformly continuous functions, for every fixed ν≥0. -/
theorem heatBCF_tendsto_zero (d : ℕ) (ν : ℝ≥0)
    (f : Space d →ᵇ F) (hf : UniformContinuous f) :
    Tendsto (fun t : ℝ≥0 => convolutionBCF (gaussianLaw d ν t) f hf) (𝓝 0) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,henv⟩ := uniformContinuous_quadratic_envelope f hf (half_pos hε)
  let C : ℝ := 2*‖f‖/δ^2
  have hC : 0 ≤ C := by
    have hf0 : 0 ≤ ‖f‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
    dsimp [C]
    positivity
  have ht : Tendsto (fun t : ℝ≥0 => ε/2+C*(d*(ν : ℝ)^2*(t : ℝ))) (𝓝 0) (𝓝 (ε/2)) := by
    have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝 0) (𝓝 0) := NNReal.continuous_coe.continuousAt.tendsto
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul tendsto_const_nhds).mul hcoe))
  have hsmall : ∀ᶠ t : ℝ≥0 in 𝓝 0, ε/2+C*(d*(ν : ℝ)^2*(t : ℝ)) < ε :=
    (tendsto_order.mp ht).2 ε (by linarith)
  filter_upwards [hsmall] with t ht
  rw [dist_eq_norm]
  exact (gaussian_convolution_envelope_bound d ν t f hf (half_pos hε).le hC henv).trans_lt ht

/-- The value at zero is itself the original bounded continuous function. -/
theorem heatBCF_zero (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ F) (hf : UniformContinuous f) :
    convolutionBCF (gaussianLaw d ν 0) f hf = f := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,henv⟩ := uniformContinuous_quadratic_envelope f hf hε
  have hC : 0 ≤ 2*‖f‖/δ^2 := by
    have hf0 : 0 ≤ ‖f‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
    positivity
  have h := gaussian_convolution_envelope_bound d ν 0 f hf hε.le hC henv
  simpa using h
end Gaussian

/-- Strong continuity in the inherited complete pair norm (the maximum of
uniform function and derivative norms). The derivative is the actual one. -/
theorem heatC1_tendsto_zero (d : ℕ) (ν : ℝ≥0) (u : BoundedC1 (Space d)) :
    Tendsto (fun t : ℝ≥0 => heatC1 d ν t u) (𝓝 0) (𝓝 u) := by
  apply tendsto_subtype_rng.mpr
  exact (heatBCF_tendsto_zero d ν u.val.1 u.property.1).prodMk_nhds
    (heatBCF_tendsto_zero d ν u.val.2 u.property.2.1)

/-- The difference represented by its actual function and actual derivative.
This explicit constructor avoids a costly subtype-algebra instance search. -/
def c1Difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : BoundedC1 E) : BoundedC1 E :=
  ⟨(u.val.1-v.val.1, u.val.2-v.val.2), u.property.1.sub v.property.1,
    u.property.2.1.sub v.property.2.1, fun x => (u.property.2.2 x).sub (v.property.2.2 x)⟩

/-- The manuscript's sum C1 norm of the heat increment also tends to zero. -/
theorem heatC1_c1Norm_sub_tendsto_zero (d : ℕ) (ν : ℝ≥0) (u : BoundedC1 (Space d)) :
    Tendsto (fun t : ℝ≥0 => c1Norm (Space d) (c1Difference (heatC1 d ν t u) u)) (𝓝 0) (𝓝 0) := by
  have hfun := ((heatBCF_tendsto_zero d ν u.val.1 u.property.1).sub (tendsto_const_nhds (x := u.val.1))).norm
  have hder := ((heatBCF_tendsto_zero d ν u.val.2 u.property.2.1).sub (tendsto_const_nhds (x := u.val.2))).norm
  simpa only [sub_self, norm_zero, add_zero] using hfun.add hder

theorem heatC1_zero (d : ℕ) (ν : ℝ≥0) (u : BoundedC1 (Space d)) : heatC1 d ν 0 u = u := by
  apply Subtype.ext
  apply Prod.ext
  · exact heatBCF_zero d ν u.val.1 u.property.1
  · exact heatBCF_zero d ν u.val.2 u.property.2.1

#print axioms heatBCF_tendsto_zero
#print axioms heatBCF_zero
#print axioms heatC1_tendsto_zero
#print axioms heatC1_c1Norm_sub_tendsto_zero
end KM.Analysis
