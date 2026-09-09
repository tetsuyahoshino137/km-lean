import KM.HeatSmoothing
import KM.C1Evolution

/-! Positive-time heat evolution in the actual bounded C1 Banach space.
These continuity and algebra results prepare the C1-valued Duhamel integral.
No mild solution or fixed-point hypothesis is introduced here. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace KM.Analysis
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

/-- Equality of values determines equality of actual C1 functions and derivatives. -/
theorem boundedC1_ext_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u w : BoundedC1 E} (h : u.val.1 = w.val.1) : u = w := by
  apply Subtype.ext
  apply Prod.ext h
  apply BoundedContinuousFunction.ext
  intro x
  have hu := u.property.2.2 x
  rw [h] at hu
  exact hu.unique (w.property.2.2 x)

theorem positiveTimeHeatC1_sub (d : ℕ) (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t)
    (φ ψ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) (hψ : UniformContinuous ψ) :
    positiveTimeHeatC1 d ν t hν ht φ hφ - positiveTimeHeatC1 d ν t hν ht ψ hψ =
      positiveTimeHeatC1 d ν t hν ht (φ-ψ) (hφ.sub hψ) := by
  apply boundedC1_ext_value
  apply BoundedContinuousFunction.ext
  intro x
  exact (integral_sub (convolution_integrable (gaussianLaw d ν t) φ x)
    (convolution_integrable (gaussianLaw d ν t) ψ x)).symm

/-- Fixed-time smoothing is Lipschitz from the value sup norm to the actual
C1 maximum norm. The sum-norm estimate gives a valid explicit upper bound. -/
theorem positiveTimeHeatC1_dist_le (d : ℕ) (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t)
    (φ ψ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) (hψ : UniformContinuous ψ) :
    dist (positiveTimeHeatC1 d ν t hν ht φ hφ) (positiveTimeHeatC1 d ν t hν ht ψ hψ) ≤
      (1+Real.sqrt (d : ℝ)/((ν : ℝ)*Real.sqrt (t : ℝ)))*dist φ ψ := by
  rw [dist_eq_norm,positiveTimeHeatC1_sub]
  calc
    _ ≤ c1Norm (Space d) (positiveTimeHeatC1 d ν t hν ht (φ-ψ) (hφ.sub hψ)) := by
      rw [boundedC1_norm]
      apply max_le_add_of_nonneg <;> rw [BoundedContinuousFunction.norm_def] <;> exact dist_nonneg
    _ ≤ _ := by
      simpa only [dist_eq_norm] using positiveTimeHeatC1_norm_le d ν t hν ht (φ-ψ) (hφ.sub hψ)

theorem positiveTimeHeatC1_continuous_family {X : Type*} [TopologicalSpace X]
    (d : ℕ) (ν t : ℝ≥0) (hν : 0 < ν) (ht : 0 < t)
    (φ : X → Space d →ᵇ Space d) (hc : Continuous φ) (hφ : ∀ x, UniformContinuous (φ x)) :
    Continuous (fun x => positiveTimeHeatC1 d ν t hν ht (φ x) (hφ x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let C := 1+Real.sqrt (d : ℝ)/((ν : ℝ)*Real.sqrt (t : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he := (Metric.tendsto_nhds.mp (hc.tendsto x)) (ε/(C+1)) (by positivity)
  filter_upwards [he] with y hy
  apply (positiveTimeHeatC1_dist_le d ν t hν ht (φ y) (φ x) (hφ y) (hφ x)).trans_lt
  have hh : C*dist (φ y) (φ x) ≤ (C+1)*dist (φ y) (φ x) := by
    nlinarith [dist_nonneg (x := φ y) (y := φ x)]
  exact hh.trans_lt ((mul_lt_mul_iff_right₀ (by positivity : 0 < C+1)).mpr hy |>.trans_eq (by field_simp))

/-- Joint continuity of heat time and a C1-valued input family, from
nonexpansiveness and the established all-time strong continuity. -/
theorem heatC1_continuous_family {X : Type*} [TopologicalSpace X]
    (d : ℕ) (ν : ℝ≥0) (r : X → ℝ≥0) (hr : Continuous r)
    (u : X → BoundedC1 (Space d)) (hu : Continuous u) :
    Continuous (fun x => heatC1 d ν (r x) (u x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have hU := (Metric.tendsto_nhds.mp (hu.tendsto x)) (ε/2) (by positivity)
  have hc := (heatC1_uniformContinuous_time d ν (u x)).continuous.comp hr
  have hR := (Metric.tendsto_nhds.mp (hc.tendsto x)) (ε/2) (by positivity)
  filter_upwards [hU,hR] with y hyU hyR
  dsimp only [Function.comp_apply] at hyR
  calc
    _ ≤ dist (heatC1 d ν (r y) (u y)) (heatC1 d ν (r y) (u x)) +
        dist (heatC1 d ν (r y) (u x)) (heatC1 d ν (r x) (u x)) := dist_triangle _ _ _
    _ ≤ dist (u y) (u x) + dist (heatC1 d ν (r y) (u x)) (heatC1 d ν (r x) (u x)) :=
      add_le_add_right (heatC1_dist_le d ν (r y) (u y) (u x)) _
    _ < ε := by linarith

/-- Split positive-time smoothing into a fixed positive smoothing step
followed by ordinary C1 heat evolution. -/
theorem heatC1_positiveTimeHeatC1 (d : ℕ) (ν s t : ℝ≥0)
    (hν : 0 < ν) (ht : 0 < t) (φ : Space d →ᵇ Space d) (hφ : UniformContinuous φ) :
    heatC1 d ν s (positiveTimeHeatC1 d ν t hν ht φ hφ) =
      positiveTimeHeatC1 d ν (s+t) hν (add_pos_of_nonneg_of_pos (zero_le s) ht) φ hφ := by
  apply boundedC1_ext_value
  exact heatBCF_semigroup ν s t φ hφ

abbrev PositiveHeatTime := {t : ℝ≥0 // 0 < t}

/-- For every continuous family of uniformly continuous bounded inputs,
positive-time smoothing is jointly continuous in time and the family index. -/
theorem positiveTimeHeatC1_jointly_continuous {X : Type*} [TopologicalSpace X]
    (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν) (φ : X → Space d →ᵇ Space d)
    (hc : Continuous φ) (hφ : ∀ x, UniformContinuous (φ x)) :
    Continuous (fun q : PositiveHeatTime × X =>
      positiveTimeHeatC1 d ν q.1.val hν q.1.property (φ q.2) (hφ q.2)) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  let a : ℝ≥0 := q₀.1.val/2
  have ha : 0 < a := by dsimp [a]; exact div_pos q₀.1.property (by norm_num)
  have haq : a < q₀.1.val := by dsimp [a]; exact half_lt_self q₀.1.property
  have hfixed := positiveTimeHeatC1_continuous_family d ν a hν ha φ hc hφ
  have hr : Continuous (fun q : PositiveHeatTime × X => q.1.val-a) := by fun_prop
  have hfull := heatC1_continuous_family d ν _ hr _ (hfixed.comp continuous_snd)
  apply hfull.continuousAt.congr_of_eventuallyEq
  have he : ∀ᶠ q : PositiveHeatTime × X in 𝓝 q₀, a < q.1.val :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.eventually (lt_mem_nhds haq)
  filter_upwards [he] with q hq
  dsimp only [Function.comp_apply]
  rw [heatC1_positiveTimeHeatC1 d ν (q.1.val-a) a hν ha (φ q.2) (hφ q.2)]
  have hsum : q.1.val-a+a = q.1.val := tsub_add_cancel_of_le hq.le
  simp only [hsum]

#print axioms positiveTimeHeatC1_dist_le
#print axioms positiveTimeHeatC1_jointly_continuous
end KM.Analysis
