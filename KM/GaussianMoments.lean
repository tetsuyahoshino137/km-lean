import KM.HeatC1

/-! Actual second moment of the Gaussian convolution law. -/
noncomputable section
namespace KM.Analysis
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

theorem gaussianReal_integrable_sq (v : ℝ≥0) :
    Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

theorem gaussianReal_second_moment (v : ℝ≥0) :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [integral_id_gaussianReal,sub_zero] using h

theorem gaussianLaw_integrable_norm_sq (d : ℕ) (ν t : ℝ≥0) :
    Integrable (fun z : Space d => ‖z‖^2) (gaussianLaw d ν t) := by
  unfold gaussianLaw
  rw [(MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding.integrable_map_iff]
  change Integrable (fun z : Fin d → ℝ => ‖WithLp.toLp 2 z‖^2) _
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  change Integrable (fun z : Fin d → ℝ => ∑ i, z i ^ 2) _
  exact integrable_finset_sum _ fun i _ =>
    integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 (ν^2*t))
      (i := i) (gaussianReal_integrable_sq _)

theorem gaussianLaw_second_moment (d : ℕ) (ν t : ℝ≥0) :
    (∫ z : Space d, ‖z‖^2 ∂gaussianLaw d ν t) = d*(ν : ℝ)^2*(t : ℝ) := by
  unfold gaussianLaw
  rw [integral_map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable
    (by fun_prop)]
  change (∫ z : Fin d → ℝ, ‖WithLp.toLp 2 z‖^2 ∂_) = _
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  change (∫ z : Fin d → ℝ, ∑ i, z i ^ 2 ∂Measure.pi (fun _ => gaussianReal 0 (ν^2*t))) = _
  rw [integral_finset_sum _ (fun i _ =>
    integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 (ν^2*t))
      (i := i) (gaussianReal_integrable_sq _))]
  calc
    _ = ∑ i : Fin d, ((ν^2*t : ℝ≥0) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 (ν^2*t))
        (i := i) (gaussianReal_integrable_sq _).aestronglyMeasurable,
        gaussianReal_second_moment]
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        NNReal.coe_mul,NNReal.coe_pow]
      ring

#print axioms gaussianLaw_second_moment
end KM.Analysis
