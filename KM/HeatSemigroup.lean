import KM.HeatContinuity

/-! The semigroup law for the actual finite-dimensional Gaussian measure
and its BUC/C1 convolution operators. -/
noncomputable section
namespace KM.Analysis
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal BoundedContinuousFunction

theorem pi_measure_conv {D : Type} [Fintype D] (μ ν : D → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi μ) ∗ (Measure.pi ν) = Measure.pi (fun i => μ i ∗ ν i) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ D
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ D μ ν
  unfold Measure.conv
  rw [← he.map_eq,Measure.map_map measurable_add e.measurable]
  change (Measure.pi (fun i => (μ i).prod (ν i))).map
    (fun x i => (x i).1+(x i).2) = _
  exact Measure.pi_map_pi (fun _ => measurable_add.aemeasurable)

theorem gaussianLaw_conv (d : ℕ) (ν s t : ℝ≥0) :
    gaussianLaw d ν s ∗ gaussianLaw d ν t = gaussianLaw d ν (s+t) := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toAddMonoidHom
  have hL : Measurable L := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  change ((Measure.pi fun _ : Fin d => gaussianReal 0 (ν^2*s)).map L) ∗
    ((Measure.pi fun _ : Fin d => gaussianReal 0 (ν^2*t)).map L) =
      (Measure.pi fun _ : Fin d => gaussianReal 0 (ν^2*(s+t))).map L
  rw [← Measure.map_conv_addMonoidHom L hL,pi_measure_conv]
  simp_rw [gaussianReal_conv_gaussianReal,zero_add,mul_add]

theorem probabilityConvolution_semigroup {d : ℕ} (ν s t : ℝ≥0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space d →ᵇ F) (hf : UniformContinuous f) (x : Space d) :
    probabilityConvolution (gaussianLaw d ν s)
      (convolutionBCF (gaussianLaw d ν t) f hf) x =
      probabilityConvolution (gaussianLaw d ν (s+t)) f x := by
  have hi : Integrable (fun p : Space d × Space d => f (x-(p.1+p.2)))
      ((gaussianLaw d ν s).prod (gaussianLaw d ν t)) := by
    apply (integrable_const ‖f‖).mono' (by fun_prop)
    exact Eventually.of_forall fun p => f.norm_coe_le_norm _
  change (∫ z : Space d, ∫ w : Space d, f ((x-z)-w) ∂gaussianLaw d ν t
    ∂gaussianLaw d ν s) = _
  simp_rw [sub_sub]
  rw [← integral_prod _ hi]
  change (∫ p : Space d × Space d, f (x-(p.1+p.2))
    ∂((gaussianLaw d ν s).prod (gaussianLaw d ν t))) = _
  rw [← integral_map (by fun_prop : AEMeasurable
    (fun p : Space d × Space d => p.1+p.2) ((gaussianLaw d ν s).prod (gaussianLaw d ν t)))
    (by fun_prop : AEStronglyMeasurable (fun z : Space d => f (x-z))
      (((gaussianLaw d ν s).prod (gaussianLaw d ν t)).map (fun p => p.1+p.2)))]
  change (∫ z, f (x-z) ∂(gaussianLaw d ν s ∗ gaussianLaw d ν t)) = _
  rw [gaussianLaw_conv]
  rfl

theorem heatBCF_semigroup {d : ℕ} (ν s t : ℝ≥0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Space d →ᵇ F) (hf : UniformContinuous f) :
    convolutionBCF (gaussianLaw d ν s) (convolutionBCF (gaussianLaw d ν t) f hf)
      (convolution_uniformContinuous _ f hf) = convolutionBCF (gaussianLaw d ν (s+t)) f hf := by
  ext x
  exact probabilityConvolution_semigroup ν s t f hf x

theorem heatC1_semigroup (d : ℕ) (ν s t : ℝ≥0) (u : BoundedC1 (Space d)) :
    heatC1 d ν s (heatC1 d ν t u) = heatC1 d ν (s+t) u := by
  apply Subtype.ext
  apply Prod.ext
  · exact heatBCF_semigroup ν s t u.val.1 u.property.1
  · exact heatBCF_semigroup ν s t u.val.2 u.property.2.1

#print axioms gaussianLaw_conv
#print axioms heatC1_semigroup
end KM.Analysis
