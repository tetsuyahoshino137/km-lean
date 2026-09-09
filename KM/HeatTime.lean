import KM.HeatSemigroup

/-! All-time continuity of the actual C1 heat semigroup. -/
noncomputable section
namespace KM.Analysis
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

theorem convolutionBCF_dist_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (f g : E →ᵇ F) (hf : UniformContinuous f) (hg : UniformContinuous g) :
    dist (convolutionBCF μ f hf) (convolutionBCF μ g hg) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm]
  have heq : convolutionBCF μ f hf-convolutionBCF μ g hg =
      convolutionBCF μ (f-g) (hf.sub hg) := by
    ext x
    exact (integral_sub (convolution_integrable μ f x) (convolution_integrable μ g x)).symm
  rw [heq]
  exact convolutionBCF_norm_le μ _ _

theorem heatC1_dist_le (d : ℕ) (ν t : ℝ≥0) (u v : BoundedC1 (Space d)) :
    dist (heatC1 d ν t u) (heatC1 d ν t v) ≤ dist u v := by
  change max (dist (convolutionBCF (gaussianLaw d ν t) u.val.1 u.property.1)
      (convolutionBCF (gaussianLaw d ν t) v.val.1 v.property.1))
    (dist (convolutionBCF (gaussianLaw d ν t) u.val.2 u.property.2.1)
      (convolutionBCF (gaussianLaw d ν t) v.val.2 v.property.2.1)) ≤
    max (dist u.val.1 v.val.1) (dist u.val.2 v.val.2)
  exact max_le_max (convolutionBCF_dist_le _ _ _ _ _) (convolutionBCF_dist_le _ _ _ _ _)

/-- A nonexpansive additive semigroup is uniformly time-continuous on each
orbit if that orbit is continuous at zero. The result is applied below to
the constructed heat operator, so these abstract inputs are discharged. -/
theorem contractive_semigroup_uniformContinuous {X : Type*} [MetricSpace X]
    (P : ℝ≥0 → X → X) (hzero : ∀ x, P 0 x = x)
    (hadd : ∀ s t x, P s (P t x) = P (s+t) x)
    (hcontract : ∀ t x y, dist (P t x) (P t y) ≤ dist x y)
    (x : X) (h0 : Tendsto (fun t : ℝ≥0 => P t x) (𝓝 0) (𝓝 x)) :
    UniformContinuous (fun t : ℝ≥0 => P t x) := by
  have hc : ContinuousAt (fun t : ℝ≥0 => P t x) 0 := by
    change Tendsto (fun t : ℝ≥0 => P t x) (𝓝 0) (𝓝 (P 0 x))
    rw [hzero]
    exact h0
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ,hδ,fun {s t} hst => ?_⟩
  have hordered (a b : ℝ≥0) (hab : a ≤ b) (hdist : dist b a < δ) :
      dist (P b x) (P a x) < ε := by
    have hsub : dist (b-a) 0 = dist b a := by
      change |((b-a : ℝ≥0) : ℝ)-0| = |(b : ℝ)-(a : ℝ)|
      rw [NNReal.coe_sub hab,sub_zero]
    have hh := hd (by rw [hsub]; exact hdist)
    rw [hzero] at hh
    have heq : P b x = P a (P (b-a) x) := by
      rw [hadd,add_tsub_cancel_of_le hab]
    rw [heq]
    exact (hcontract a (P (b-a) x) x).trans_lt hh
  rcases le_total s t with h | h
  · rw [dist_comm]
    exact hordered s t h (by simpa only [dist_comm] using hst)
  · exact hordered t s h hst

theorem heatC1_uniformContinuous_time (d : ℕ) (ν : ℝ≥0) (u : BoundedC1 (Space d)) :
    UniformContinuous (fun t : ℝ≥0 => heatC1 d ν t u) :=
  contractive_semigroup_uniformContinuous (heatC1 d ν) (heatC1_zero d ν)
    (heatC1_semigroup d ν) (heatC1_dist_le d ν) u (heatC1_tendsto_zero d ν u)

#print axioms heatC1_uniformContinuous_time
end KM.Analysis
