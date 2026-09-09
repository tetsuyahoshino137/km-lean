import KM.HeatTime

/-! Joint strong continuity of the actual heat semigroup on bounded uniformly
continuous functions, with arbitrary Banach-valued codomain. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace KM.Analysis
open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

abbrev ucBCF (d : ℕ) (F : Type*) [NormedAddCommGroup F] :=
  {f : Space d →ᵇ F // UniformContinuous f}

def heatUCBCF (d : ℕ) (ν t : ℝ≥0) (f : ucBCF d F) : ucBCF d F :=
  ⟨convolutionBCF (gaussianLaw d ν t) f.val f.property,
    convolution_uniformContinuous _ f.val f.property⟩

theorem heatBCF_uniformContinuous_time (d : ℕ) (ν : ℝ≥0)
    (f : Space d →ᵇ F) (hf : UniformContinuous f) :
    UniformContinuous (fun t : ℝ≥0 => convolutionBCF (gaussianLaw d ν t) f hf) := by
  have h0 (q : ucBCF d F) : heatUCBCF d ν 0 q = q :=
    Subtype.ext (heatBCF_zero d ν q.val q.property)
  have hadd (s t : ℝ≥0) (q : ucBCF d F) :
      heatUCBCF d ν s (heatUCBCF d ν t q) = heatUCBCF d ν (s+t) q :=
    Subtype.ext (heatBCF_semigroup ν s t q.val q.property)
  have hcon (t : ℝ≥0) (q r : ucBCF d F) :
      dist (heatUCBCF d ν t q) (heatUCBCF d ν t r) ≤ dist q r :=
    convolutionBCF_dist_le _ q.val r.val q.property r.property
  have hlim : Tendsto (fun t => heatUCBCF d ν t (⟨f,hf⟩ : ucBCF d F)) (𝓝 0) (𝓝 ⟨f,hf⟩) :=
    tendsto_subtype_rng.mpr (heatBCF_tendsto_zero d ν f hf)
  exact uniformContinuous_subtype_val.comp
    (contractive_semigroup_uniformContinuous (heatUCBCF d ν) h0 hadd hcon ⟨f,hf⟩ hlim)

theorem heatBCF_continuous_family {X : Type*} [TopologicalSpace X]
    (d : ℕ) (ν : ℝ≥0) (r : X → ℝ≥0) (hr : Continuous r)
    (q : X → Space d →ᵇ F) (hq : Continuous q) (huc : ∀ x, UniformContinuous (q x)) :
    Continuous (fun x => convolutionBCF (gaussianLaw d ν (r x)) (q x) (huc x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have hQ := (Metric.tendsto_nhds.mp (hq.tendsto x)) (ε/2) (by positivity)
  have hc := (heatBCF_uniformContinuous_time d ν (q x) (huc x)).continuous.comp hr
  have hR := (Metric.tendsto_nhds.mp (hc.tendsto x)) (ε/2) (by positivity)
  filter_upwards [hQ,hR] with y hyQ hyR
  dsimp only [Function.comp_apply] at hyR
  exact (dist_triangle _ (convolutionBCF (gaussianLaw d ν (r y)) (q x) (huc x)) _).trans_lt
    ((add_le_add_right (convolutionBCF_dist_le _ _ _ _ _) _).trans_lt (by linarith))

#print axioms heatBCF_uniformContinuous_time
#print axioms heatBCF_continuous_family
end KM.Analysis
