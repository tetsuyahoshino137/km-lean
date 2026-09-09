import KM.GaussianMoments
import KM.LaplacianTrace
import KM.GaussianDensity
import Mathlib.Probability.Independence.Integration

/-! Coordinate means, covariance, and scaling of the actual Gaussian law.
These supply the generator's Taylor cancellation, without assumed moments. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

theorem gaussianPi_integral_coordinate (d : ℕ) (v : ℝ≥0) (i : Fin d) :
    (∫ z : Fin d → ℝ,z i ∂Measure.pi (fun _ : Fin d => gaussianReal 0 v)) = 0 := by
  have h := integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 v) (i := i)
    aestronglyMeasurable_id
  simpa only [id_eq,integral_id_gaussianReal] using h

theorem gaussianPi_integral_coordinate_mul (d : ℕ) (v : ℝ≥0) (i j : Fin d) :
    (∫ z : Fin d → ℝ,z i*z j ∂Measure.pi (fun _ : Fin d => gaussianReal 0 v)) =
      if i = j then (v : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true,← sq]
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 v) (i := i)
      (gaussianReal_integrable_sq v).aestronglyMeasurable,gaussianReal_second_moment]
  · rw [if_neg hij]
    have hind := (iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 v)
      (X := fun _ : Fin d => (id : ℝ → ℝ)) (fun _ => measurable_id.aemeasurable)).indepFun hij
    have h := hind.integral_fun_mul_eq_mul_integral
      (continuous_apply i).aestronglyMeasurable (continuous_apply j).aestronglyMeasurable
    simpa only [id_eq,gaussianPi_integral_coordinate,zero_mul] using h

theorem gaussianLaw_integral_coordinate (d : ℕ) (ν t : ℝ≥0) (i : Fin d) :
    (∫ z : Space d,z i ∂gaussianLaw d ν t) = 0 := by
  unfold gaussianLaw
  rw [integral_map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).aestronglyMeasurable]
  exact gaussianPi_integral_coordinate d (ν^2*t) i

theorem gaussianLaw_integral_coordinate_mul (d : ℕ) (ν t : ℝ≥0) (i j : Fin d) :
    (∫ z : Space d,z i*z j ∂gaussianLaw d ν t) =
      if i = j then (ν : ℝ)^2*(t : ℝ) else 0 := by
  unfold gaussianLaw
  rw [integral_map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable (by fun_prop)]
  simpa only [NNReal.coe_mul,NNReal.coe_pow] using gaussianPi_integral_coordinate_mul d (ν^2*t) i j

theorem gaussianLaw_integrable_coordinate_mul (d : ℕ) (ν t : ℝ≥0) (i j : Fin d) :
    Integrable (fun z : Space d => z i*z j) (gaussianLaw d ν t) := by
  apply (gaussianLaw_integrable_norm_sq d ν t).mono' (by fun_prop)
  apply ae_of_all
  intro z
  rw [norm_mul]
  calc
    _ ≤ ‖z‖*‖z‖ := mul_le_mul (PiLp.norm_apply_le z i) (PiLp.norm_apply_le z j)
      (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- Scaling the fixed standard product law realizes precisely the paper's
variance ν²t, including the zero-noise and zero-time cases. -/
theorem gaussianLaw_standard_scaling (d : ℕ) (ν t : ℝ≥0) :
    (gaussianLaw d 1 1).map (fun z : Space d => ((ν : ℝ)*Real.sqrt (t : ℝ)) • z) =
      gaussianLaw d ν t := by
  let c : ℝ := (ν : ℝ)*Real.sqrt (t : ℝ)
  let P := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  have hc2 : c^2 = ((ν^2*t : ℝ≥0) : ℝ) := by
    dsimp [c]
    simp only [mul_pow,Real.sq_sqrt t.coe_nonneg,NNReal.coe_mul,NNReal.coe_pow]
  have hcoord : P.map (fun z : Fin d → ℝ => fun i => c*z i) =
      Measure.pi (fun _ : Fin d => gaussianReal 0 (ν^2*t)) := by
    rw [Measure.pi_map_pi (fun _ => (by fun_prop))]
    congr 1
    funext i
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero,mul_one]
    congr 1
    exact NNReal.eq hc2
  change ((Measure.pi (fun _ : Fin d => gaussianReal 0 (1^2*1))).map
    (MeasurableEquiv.toLp 2 (Fin d → ℝ))).map (fun z : Space d => c • z) = _
  norm_num only [one_pow,one_mul]
  rw [Measure.map_map (by fun_prop) (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable]
  have heq : (fun z : Fin d → ℝ => c • (MeasurableEquiv.toLp 2 (Fin d → ℝ)) z) =
      (fun z : Fin d → ℝ => (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (fun i => c*z i)) := by
    funext z
    rfl
  change P.map (fun z => c • (MeasurableEquiv.toLp 2 (Fin d → ℝ)) z) = _
  rw [heq]
  change P.map ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) ∘ (fun z : Fin d → ℝ => fun i => c*z i)) = _
  rw [← Measure.map_map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable (by fun_prop),hcoord]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem gaussianLaw_integrable_bilinear (d : ℕ) (ν t : ℝ≥0)
    (M : Space d →L[ℝ] Space d →L[ℝ] E) :
    Integrable (fun z => M z z) (gaussianLaw d ν t) := by
  apply ((gaussianLaw_integrable_norm_sq d ν t).const_mul ‖M‖).mono' (by fun_prop)
  apply ae_of_all
  intro z
  exact (bilinear_norm_le d M z z).trans_eq (by ring)

theorem gaussianLaw_integrable_coordinate (d : ℕ) (ν t : ℝ≥0) (i : Fin d) :
    Integrable (fun z : Space d => z i) (gaussianLaw d ν t) := by
  apply (gaussianLaw_integrable_norm d ν t).mono' (by
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).aestronglyMeasurable)
  exact ae_of_all _ (fun z => PiLp.norm_apply_le z i)

theorem gaussianLaw_integrable_linear (d : ℕ) (ν t : ℝ≥0) (D : Space d →L[ℝ] E) :
    Integrable (fun z => D z) (gaussianLaw d ν t) := by
  apply ((gaussianLaw_integrable_norm d ν t).const_mul ‖D‖).mono' (by fun_prop)
  exact ae_of_all _ D.le_opNorm

theorem gaussianLaw_integral_linear (d : ℕ) (ν t : ℝ≥0) (D : Space d →L[ℝ] E) :
    (∫ z,D z ∂gaussianLaw d ν t) = 0 := by
  have heq : (fun z : Space d => D z) = fun z : Space d => ∑ i : Fin d,
      z i • D (EuclideanSpace.single i 1) := by
    funext z
    have hs : (∑ i : Fin d,z i • EuclideanSpace.single i 1) = z := by
      ext k
      change (EuclideanSpace.proj k) (∑ i : Fin d,z i • EuclideanSpace.single i 1) = z k
      rw [map_sum]
      simp [map_smul,EuclideanSpace.proj,PiLp.proj_apply,EuclideanSpace.single_apply]
    calc
      D z = D (∑ i : Fin d,z i • EuclideanSpace.single i 1) := by rw [hs]
      _ = _ := by rw [map_sum]; simp only [map_smul]
  rw [heq,integral_finset_sum _ (fun i _ =>
    (gaussianLaw_integrable_coordinate d ν t i).smul_const _)]
  simp only [integral_smul_const,gaussianLaw_integral_coordinate,zero_smul,Finset.sum_const_zero]

/-- Covariance contracts the actual second derivative to its Euclidean trace.
No symmetry is needed for this Gaussian expectation identity. -/
theorem gaussianLaw_integral_bilinear (d : ℕ) (ν t : ℝ≥0)
    (M : Space d →L[ℝ] Space d →L[ℝ] E) :
    (∫ z,M z z ∂gaussianLaw d ν t) = ((ν : ℝ)^2*(t : ℝ)) • traceBilinear d M := by
  have heq : (fun z : Space d => M z z) = fun z : Space d => ∑ i : Fin d, ∑ j : Fin d,
      (z i*z j) • M (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    funext z
    have hs : (∑ i : Fin d,z i • EuclideanSpace.single i 1) = z := by
      ext k
      change (EuclideanSpace.proj k) (∑ i : Fin d,z i • EuclideanSpace.single i 1) = z k
      rw [map_sum]
      simp [map_smul,EuclideanSpace.proj,PiLp.proj_apply,EuclideanSpace.single_apply]
    calc
      M z z = M (∑ i : Fin d,z i • EuclideanSpace.single i 1)
        (∑ i : Fin d,z i • EuclideanSpace.single i 1) := by rw [hs]
      _ = _ := by
        simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
          Finset.smul_sum,smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  rw [heq,integral_finset_sum]
  · simp_rw [integral_finset_sum _ (fun j _ =>
      (gaussianLaw_integrable_coordinate_mul d ν t _ j).smul_const _),
      integral_smul_const,gaussianLaw_integral_coordinate_mul]
    simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [traceBilinear,Finset.smul_sum]
  · intro i _
    exact integrable_finset_sum _ (fun j _ =>
      (gaussianLaw_integrable_coordinate_mul d ν t i j).smul_const _)

/-- Use the fixed standard Gaussian space for all positive or degenerate times. -/
theorem gaussianLaw_integral_standard_scaling (d : ℕ) (ν t : ℝ≥0) (F : Space d → E)
    (hF : AEStronglyMeasurable F (gaussianLaw d ν t)) :
    (∫ z,F z ∂gaussianLaw d ν t) =
      ∫ z,F (((ν : ℝ)*Real.sqrt (t : ℝ)) • z) ∂gaussianLaw d 1 1 := by
  rw [← gaussianLaw_standard_scaling] at hF ⊢
  exact integral_map (by fun_prop) hF

#print axioms gaussianLaw_integral_linear
#print axioms gaussianLaw_integral_bilinear
#print axioms gaussianLaw_integral_coordinate_mul
#print axioms gaussianLaw_standard_scaling
end KM.Analysis
