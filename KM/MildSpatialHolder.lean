import KM.MildSpatialTools
import KM.HeatTimePowers
import KM.MildGluing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual Duhamel derivative has a global spatial Hölder bound. The
heat-kernel premise is discharged with the proved all-space heat estimate. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal

lemma lag_gradient_holder_integral {α : ℝ} (hα : α < 1) (t : ℝ) :
    (∫ r in (0 : ℝ)..t,r^(-(1+α)/2)) = 2*t^((1-α)/2)/(1-α) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < -(1+α)/2)),
    Real.zero_rpow (by linarith : -(1+α)/2+1 ≠ 0),sub_zero]
  rw [show -(1+α)/2+1 = (1-α)/2 by ring]
  field_simp

theorem duhamel_derivative_holder (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M α t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (hα : 0 ≤ α) (hα1 : α < 1) (ht : 0 ≤ t)
    (x y : Space d) :
    ‖(duhamel d ν hν F hF t).val.2 x-(duhamel d ν hν F hF t).val.2 y‖ ≤
      ((GenericSmoothing.gradientHolderConstant d ν α*M)*
        (2*t^((1-α)/2)/(1-α)))*‖x-y‖^α := by
  have hM₀ : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  have hC₀ := GenericSmoothing.gradientHolderConstant_nonneg d ν α
  let C := fun r : ℝ => (GenericSmoothing.gradientHolderConstant d ν α*M)*r^(-(1+α)/2)
  have hC : IntervalIntegrable C volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -(1+α)/2)).const_mul _
  have hk : ∀ r ∈ Set.Ioc 0 t, ∀ x y : Space d,
      ‖(duhamelKernel d ν hν F hF t r).val.2 x-
        (duhamelKernel d ν hν F hF t r).val.2 y‖ ≤ C r*‖x-y‖^α := by
    intro r hr x y
    simp only [duhamelKernel,dif_pos hr.1]
    have he := GenericSmoothing.positiveTimeHeatC1_derivative_holder d ν (Real.toNNReal r)
      hν (Real.toNNReal_pos.mpr hr.1) (F (t-r)) (hF (t-r)) hα hα1.le x y
    rw [Real.coe_toNNReal r hr.1.le] at he
    apply he.trans
    dsimp only [C]
    gcongr
    · exact Real.rpow_nonneg hr.1.le _
    · exact hM (t-r)
  have hh := c1Integral_derivative_holder d (duhamelKernel d ν hν F hF t) ht
    (duhamel_intervalIntegrable d ν hν F hc hF hM ht) C hC hk x y
  change ‖(duhamel d ν hν F hF t).val.2 x-(duhamel d ν hν F hF t).val.2 y‖ ≤ _ at hh
  dsimp only [C] at hh
  rw [intervalIntegral.integral_const_mul,lag_gradient_holder_integral hα1] at hh
  exact hh

/-- On any time interval contained in [0,1], the constant is independent
of the chosen evaluation time. -/
theorem duhamel_derivative_holder_uniform (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F : ℝ → Space d →ᵇ Space d) (hc : Continuous F) (hF : ∀ s, UniformContinuous (F s))
    {M α t : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) (hα : 0 ≤ α) (hα1 : α < 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (x y : Space d) :
    ‖(duhamel d ν hν F hF t).val.2 x-(duhamel d ν hν F hF t).val.2 y‖ ≤
      ((GenericSmoothing.gradientHolderConstant d ν α*M)*2/(1-α))*‖x-y‖^α := by
  have hM₀ : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  have hC₀ := GenericSmoothing.gradientHolderConstant_nonneg d ν α
  apply (duhamel_derivative_holder d ν hν F hc hF hM hα hα1 ht x y).trans
  have hp : t^((1-α)/2) ≤ 1 := Real.rpow_le_one ht ht1 (by linarith)
  calc
    _ ≤ ((GenericSmoothing.gradientHolderConstant d ν α*M)*(2*1/(1-α)))*‖x-y‖^α := by
      gcongr
      linarith
    _ = _ := by ring


/-- The actual mild solution has a global-in-space, uniform-in-time Hölder
bound on Du whenever the initial derivative does. The forcing bound is the
actual continuous-path norm, hence fixed before any finite noise size. -/
theorem mildSolution_derivative_holder (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (u0 : BoundedC1 (Space d))
    (u : C1Path (E := Space d) T) (hu : IsMildSolution d ν f hLip hT u0 u)
    {α H₀ : ℝ} (hα : 0 ≤ α) (hα1 : α < 1)
    (hinitial : ∀ x y : Space d, ‖u0.val.2 x-u0.val.2 y‖ ≤ H₀*‖x-y‖^α)
    (t : Set.Icc (0 : ℝ) T) (x y : Space d) :
    ‖(u t).val.2 x-(u t).val.2 y‖ ≤
      (H₀+(GenericSmoothing.gradientHolderConstant d ν α*‖forcingPath f hLip u‖)*
        2/(1-α))*‖x-y‖^α := by
  have hi := heatC1_derivative_holder d ν (Real.toNNReal t.val) u0 hinitial x y
  have hn := duhamel_derivative_holder_uniform d ν hν
    (extendedForcing d f hLip hT u) (extendedForcing_continuous d f hLip hT u)
    (extendedForcing_uniformContinuous d f hLip hT u)
    (extendedForcing_bound d f hLip hT u) hα hα1 t.property.1 (t.property.2.trans hT1) x y
  rw [mildSolution_c1_eq d ν hν f hLip hT u0 u hu t]
  change ‖((heatC1 d ν (Real.toNNReal t.val) u0).val.2 x+
      (nonlinearDuhamel d ν hν f hLip hT u t.val).val.2 x)-
    ((heatC1 d ν (Real.toNNReal t.val) u0).val.2 y+
      (nonlinearDuhamel d ν hν f hLip hT u t.val).val.2 y)‖ ≤ _
  have heq : ((heatC1 d ν (Real.toNNReal t.val) u0).val.2 x+
      (nonlinearDuhamel d ν hν f hLip hT u t.val).val.2 x)-
    ((heatC1 d ν (Real.toNNReal t.val) u0).val.2 y+
      (nonlinearDuhamel d ν hν f hLip hT u t.val).val.2 y) =
    ((heatC1 d ν (Real.toNNReal t.val) u0).val.2 x-
      (heatC1 d ν (Real.toNNReal t.val) u0).val.2 y)+
    ((nonlinearDuhamel d ν hν f hLip hT u t.val).val.2 x-
      (nonlinearDuhamel d ν hν f hLip hT u t.val).val.2 y) := by abel
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add hi hn).trans_eq (by ring))

#print axioms mildSolution_derivative_holder
#print axioms duhamel_derivative_holder
#print axioms duhamel_derivative_holder_uniform
end KM.Analysis
