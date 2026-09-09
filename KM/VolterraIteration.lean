import KM.Volterra

/-!
# Actual iteration of the weakly singular Volterra inequality

Source: `260908main5.tex`, lines 1598–1609. The scalar recurrence is an
explicit input; the double integral's integrability, Fubini exchange and
self-substitution are proved here. No PDE solution is assumed to exist.
-/

set_option maxHeartbeats 800000
noncomputable section
namespace KM.Analysis
open MeasureTheory intervalIntegral Set Filter
open scoped Topology

def sqrtKernel (u : ℝ) : ℝ := (Real.sqrt u)⁻¹

theorem sqrtKernel_nonneg (u : ℝ) : 0 ≤ sqrtKernel u :=
  inv_nonneg.mpr (Real.sqrt_nonneg u)

theorem sqrtKernel_zero {u : ℝ} (hu : u ≤ 0) : sqrtKernel u = 0 := by
  simp [sqrtKernel, Real.sqrt_eq_zero_of_nonpos hu]

theorem sqrtKernel_measurable : Measurable sqrtKernel :=
  Real.continuous_sqrt.measurable.inv

theorem sqrtKernel_intervalIntegrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => sqrtKernel (t-s)) volume 0 t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · apply intervalIntegrable_of_integral_ne_zero
    rw [show (∫ s in (0 : ℝ)..t, sqrtKernel (t-s)) = 2 * Real.sqrt t from singular_sqrt_integral ht.le]
    positivity

theorem sqrtKernel_pair_intervalIntegrable {r t : ℝ} (hrt : r < t) :
    IntervalIntegrable (fun s => sqrtKernel (t-s) * sqrtKernel (s-r)) volume r t := by
  apply intervalIntegrable_of_integral_ne_zero
  rw [show (∫ s in r..t, sqrtKernel (t-s) * sqrtKernel (s-r)) = Real.pi from
    singular_sqrt_convolution hrt]
  exact Real.pi_ne_zero

/-- The kernel vanishes below the triangle, including its diagonal. -/
theorem sqrtKernel_pair_left_zero {r t s : ℝ} (hs : s ≤ r) :
    sqrtKernel (t-s) * sqrtKernel (s-r) = 0 := by
  rw [sqrtKernel_zero (sub_nonpos.mpr hs), mul_zero]

theorem sqrtKernel_pair_left_integrable {r t : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable (fun s => sqrtKernel (t-s) * sqrtKernel (s-r)) volume 0 r := by
  apply (intervalIntegral.intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 r).congr
  intro s hs
  rw [uIoc_of_le hr] at hs
  exact (sqrtKernel_pair_left_zero hs.2).symm

theorem sqrtKernel_pair_rectangle_integrable {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    IntervalIntegrable (fun s => sqrtKernel (t-s) * sqrtKernel (s-r)) volume 0 t :=
  (sqrtKernel_pair_left_integrable hr).trans (sqrtKernel_pair_intervalIntegrable hrt)

theorem sqrtKernel_pair_rectangle_integral {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    (∫ s in (0 : ℝ)..t, sqrtKernel (t-s) * sqrtKernel (s-r)) = Real.pi := by
  have hzero : (∫ s in (0 : ℝ)..r, sqrtKernel (t-s) * sqrtKernel (s-r)) = 0 := by
    calc
      _ = ∫ _s in (0 : ℝ)..r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hr] at hs
        exact sqrtKernel_pair_left_zero hs.2
      _ = 0 := by simp
  rw [← integral_add_adjacent_intervals (sqrtKernel_pair_left_integrable hr)
    (sqrtKernel_pair_intervalIntegrable hrt), hzero, zero_add]
  exact singular_sqrt_convolution hrt

theorem ae_mem_Ioo_restrict_Ioc (t : ℝ) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioc 0 t), r ∈ Ioo 0 t := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) t =ᵐ[volume] Ioc 0 t)]
  exact ae_restrict_mem measurableSet_Ioo

/-- Absolute integrability on the full square, with the lower triangle
selected by the vanishing kernel. It is derived by the product criterion. -/
theorem sqrtKernel_double_integrable {L : ℝ → ℝ} (hc : Continuous L)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : ℝ × ℝ => sqrtKernel (t-p.1) * sqrtKernel (p.1-p.2) * L p.2)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
  let μ := volume.restrict (Ioc (0 : ℝ) t)
  have hm : Measurable (fun p : ℝ × ℝ => sqrtKernel (t-p.1) * sqrtKernel (p.1-p.2) * L p.2) :=
    ((sqrtKernel_measurable.comp (measurable_const.sub measurable_fst)).mul
      (sqrtKernel_measurable.comp (measurable_fst.sub measurable_snd))).mul
        (hc.measurable.comp measurable_snd)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_mem_Ioo_restrict_Ioc t] with r hr
    exact ((sqrtKernel_pair_rectangle_integrable hr.1.le hr.2).mul_const (L r)).1
  · have hnorm (r : ℝ) (hr : r ∈ Ioo 0 t) :
        (∫ s, ‖sqrtKernel (t-s) * sqrtKernel (s-r) * L r‖ ∂μ) = Real.pi * ‖L r‖ := by
      rw [← intervalIntegral.integral_of_le ht]
      calc
        _ = ∫ s in (0 : ℝ)..t, (sqrtKernel (t-s) * sqrtKernel (s-r)) * ‖L r‖ := by
          apply intervalIntegral.integral_congr
          intro s _
          dsimp only
          rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (sqrtKernel_nonneg _) (sqrtKernel_nonneg _))]
        _ = Real.pi * ‖L r‖ := by
          rw [intervalIntegral.integral_mul_const, sqrtKernel_pair_rectangle_integral hr.1.le hr.2]
    apply ((continuous_const.mul hc.norm : Continuous (fun r => Real.pi * ‖L r‖)).intervalIntegrable 0 t).1.congr
    filter_upwards [ae_mem_Ioo_restrict_Ioc t] with r hr
    exact (hnorm r hr).symm

/-- Extending the inner integration interval adds only zero values. -/
theorem sqrtKernel_inner_rectangle {L : ℝ → ℝ} (hc : Continuous L)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ r in (0 : ℝ)..t, sqrtKernel (s-r) * L r) =
      ∫ r in (0 : ℝ)..s, sqrtKernel (s-r) * L r := by
  have hleft := (sqrtKernel_intervalIntegrable hs).mul_continuousOn hc.continuousOn
  have hright : IntervalIntegrable (fun r => sqrtKernel (s-r) * L r) volume s t := by
    apply (intervalIntegral.intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume s t).congr
    intro r hr
    rw [uIoc_of_le hst] at hr
    dsimp only
    rw [sqrtKernel_zero (sub_nonpos.mpr hr.1.le), zero_mul]
  have hzero : (∫ r in s..t, sqrtKernel (s-r) * L r) = 0 := by
    calc
      _ = ∫ _r in s..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hst] at hr
        dsimp only
        rw [sqrtKernel_zero (sub_nonpos.mpr hr.1), zero_mul]
      _ = 0 := by simp
  rw [← integral_add_adjacent_intervals hleft hright, hzero, add_zero]

theorem sqrtKernel_double_inner_eq {L : ℝ → ℝ} (hc : Continuous L)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    sqrtKernel (t-s) * (∫ r in (0 : ℝ)..s, sqrtKernel (s-r) * L r) =
      ∫ r in Ioc (0 : ℝ) t, sqrtKernel (t-s) * sqrtKernel (s-r) * L r := by
  rw [← intervalIntegral.integral_of_le (hs.trans hst), ← sqrtKernel_inner_rectangle hc hs hst,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  ring

/-- The self-substitution's outer integral is integrable, not just defined. -/
theorem sqrtKernel_double_intervalIntegrable {L : ℝ → ℝ} (hc : Continuous L)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s => sqrtKernel (t-s) * (∫ r in (0 : ℝ)..s, sqrtKernel (s-r) * L r)) volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
  apply (sqrtKernel_double_integrable hc ht).integral_prod_left.congr
  filter_upwards [ae_mem_Ioo_restrict_Ioc t] with s hs
  exact (sqrtKernel_double_inner_eq hc hs.1.le hs.2.le).symm

/-- Actual Fubini calculation of the iterated weakly singular convolution. -/
theorem sqrtKernel_double_integral {L : ℝ → ℝ} (hc : Continuous L)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, sqrtKernel (t-s) *
      (∫ r in (0 : ℝ)..s, sqrtKernel (s-r) * L r)) =
        Real.pi * (∫ r in (0 : ℝ)..t, L r) := by
  have hF := sqrtKernel_double_integrable hc ht
  calc
    _ = ∫ s in Ioc (0 : ℝ) t, ∫ r in Ioc (0 : ℝ) t,
        sqrtKernel (t-s) * sqrtKernel (s-r) * L r := by
      rw [intervalIntegral.integral_of_le ht]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_mem_Ioo_restrict_Ioc t] with s hs
      exact sqrtKernel_double_inner_eq hc hs.1.le hs.2.le
    _ = ∫ r in Ioc (0 : ℝ) t, ∫ s in Ioc (0 : ℝ) t,
        sqrtKernel (t-s) * sqrtKernel (s-r) * L r :=
      MeasureTheory.integral_integral_swap hF
    _ = ∫ r in Ioc (0 : ℝ) t, Real.pi * L r := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_mem_Ioo_restrict_Ioc t] with r hr
      rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_mul_const,
        sqrtKernel_pair_rectangle_integral hr.1.le hr.2]
    _ = Real.pi * (∫ r in (0 : ℝ)..t, L r) := by
      rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le ht]

/-- Self-substitution gives the ordinary integral inequality. The constants
come from the actual integrals 2√t and π, with t ≤ 1. -/
theorem sqrtKernel_self_substitution_on {L : ℝ → ℝ} (hc : Continuous L)
    {L₀ κ : ℝ} (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ)
    {T : ℝ} (hT : T ≤ 1)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T,
      L t ≤ L₀ + κ * (∫ s in (0 : ℝ)..t, sqrtKernel (t-s) * L s)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      L t ≤ L₀ * (1 + 2 * κ) + Real.pi * κ^2 * (∫ s in (0 : ℝ)..t, L s) := by
  intro t ht
  have hi₁ := (sqrtKernel_intervalIntegrable ht.1).mul_const L₀
  have hi₂ := (sqrtKernel_double_intervalIntegrable hc ht.1).const_mul κ
  have hiL := (sqrtKernel_intervalIntegrable ht.1).mul_continuousOn hc.continuousOn
  have hmono := intervalIntegral.integral_mono_on ht.1 hiL (hi₁.add hi₂) (fun s hs => by
    have h := mul_le_mul_of_nonneg_left (hbound s ⟨hs.1, hs.2.trans ht.2⟩)
      (sqrtKernel_nonneg (t-s))
    nlinarith)
  rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, sqrtKernel_double_integral hc ht.1,
    show (∫ s in (0 : ℝ)..t, sqrtKernel (t-s)) = 2 * Real.sqrt t from singular_sqrt_integral ht.1] at hmono
  have hsqrt : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt (ht.2.trans hT)
  calc
    L t ≤ L₀ + κ * (∫ s in (0 : ℝ)..t, sqrtKernel (t-s) * L s) := hbound t ht
    _ ≤ L₀ + κ * (2 * Real.sqrt t * L₀ + κ * (Real.pi * (∫ s in (0 : ℝ)..t, L s))) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hmono hκ) L₀
    _ ≤ L₀ + κ * (2 * L₀ + κ * (Real.pi * (∫ s in (0 : ℝ)..t, L s))) := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ hκ
      apply add_le_add_right
      nlinarith
    _ = L₀ * (1 + 2 * κ) + Real.pi * κ^2 * (∫ s in (0 : ℝ)..t, L s) := by ring

theorem sqrtKernel_self_substitution {L : ℝ → ℝ} (hc : Continuous L)
    {L₀ κ : ℝ} (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      L t ≤ L₀ + κ * (∫ s in (0 : ℝ)..t, sqrtKernel (t-s) * L s)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      L t ≤ L₀ * (1 + 2 * κ) + Real.pi * κ^2 * (∫ s in (0 : ℝ)..t, L s) :=
  sqrtKernel_self_substitution_on hc hL₀ hκ le_rfl hbound

theorem singular_volterra_bound_continuous_on {L : ℝ → ℝ} (hc : Continuous L)
    {L₀ κ : ℝ} (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ)
    {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ L t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T,
      L t ≤ L₀ + κ * (∫ s in (0 : ℝ)..t, sqrtKernel (t-s) * L s)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      L t ≤ L₀ * (1 + 2 * κ) * Real.exp (Real.pi * κ^2 * t) := by
  exact integral_gronwall hc.continuousOn (by positivity) (by positivity) hT₀ hL
    (sqrtKernel_self_substitution_on hc hL₀ hκ hT₁ hbound)

theorem singular_volterra_bound_continuous {L : ℝ → ℝ} (hc : Continuous L)
    {L₀ κ : ℝ} (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ L t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      L t ≤ L₀ + κ * (∫ s in (0 : ℝ)..t, sqrtKernel (t-s) * L s)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      L t ≤ L₀ * (1 + 2 * κ) * Real.exp (Real.pi * κ^2 * t) :=
  singular_volterra_bound_continuous_on hc hL₀ hκ (by norm_num) le_rfl hL hbound

/-- The manuscript's gradient bound on any existing interval [0,T], T≤1.
The weakly singular inequality is the explicit input; no integrability,
Fubini, ordinary Gronwall inequality, or PDE solution is assumed. -/
theorem singular_volterra_bound_on {L : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn L (Icc (0 : ℝ) T)) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    {L₀ κ : ℝ} (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ L t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T,
      L t ≤ L₀ + κ * (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹ * L s)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      L t ≤ L₀ * (1 + 2 * κ) * Real.exp (Real.pi * κ^2 * t) := by
  let e : ℝ → ℝ := fun t => max 0 (min T t)
  have he (t : ℝ) : e t ∈ Icc (0 : ℝ) T :=
    ⟨le_max_left _ _, max_le hT₀ (min_le_left _ _)⟩
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : e t = t := by
    simp only [e, min_eq_right ht.2, max_eq_right ht.1]
  have hce : Continuous (L ∘ e) := hc.comp_continuous (by dsimp [e]; fun_prop) he
  have h := singular_volterra_bound_continuous_on hce hL₀ hκ hT₀ hT₁
    (fun t ht => by simpa only [Function.comp_apply, heq t ht] using hL t ht)
    (fun t ht => by
      rw [Function.comp_apply, heq t ht]
      have hi : (∫ s in (0 : ℝ)..t, sqrtKernel (t-s) * (L ∘ e) s) =
          ∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹ * L s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        dsimp only [Function.comp_apply]
        rw [heq s ⟨hs.1, hs.2.trans ht.2⟩]
        rfl
      rw [hi]
      exact hbound t ht)
  intro t ht
  simpa only [Function.comp_apply, heq t ht] using h t ht

/-- The original [0,1] form is preserved as a specialization. -/
theorem singular_volterra_bound {L : ℝ → ℝ} (hc : ContinuousOn L (Icc (0 : ℝ) 1))
    {L₀ κ : ℝ} (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ L t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      L t ≤ L₀ + κ * (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹ * L s)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      L t ≤ L₀ * (1 + 2 * κ) * Real.exp (Real.pi * κ^2 * t) :=
  singular_volterra_bound_on hc (by norm_num) le_rfl hL₀ hκ hL hbound

/-- A scalar gradient envelope depending only on the fixed initial data. -/
def volterraGradientBound (L₀ κ : ℝ) : ℝ :=
  L₀ * (1 + 2 * κ) * Real.exp (Real.pi * κ^2)

theorem volterraGradientBound_nonneg {L₀ κ : ℝ} (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ) :
    0 ≤ volterraGradientBound L₀ κ := by unfold volterraGradientBound; positivity

/-- The same bound holds before any existing endpoint T≤1. -/
theorem singular_volterra_uniform_bound_on {L : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn L (Icc (0 : ℝ) T)) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    {L₀ κ : ℝ} (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ L t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T,
      L t ≤ L₀ + κ * (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹ * L s)) :
    ∀ t ∈ Icc (0 : ℝ) T, L t ≤ volterraGradientBound L₀ κ := by
  intro t ht
  apply (singular_volterra_bound_on hc hT₀ hT₁ hL₀ hκ hL hbound t ht).trans
  unfold volterraGradientBound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht.2.trans hT₁)
    (mul_nonneg Real.pi_pos.le (sq_nonneg κ))

/-- Combine the proved gradient estimate with the scalar value estimate of a
mild solution. The value estimate remains an explicit input, not a PDE claim. -/
theorem value_gradient_uniform_bound_on {U L : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn L (Icc (0 : ℝ) T)) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    {V₀ B L₀ κ : ℝ} (hB : 0 ≤ B) (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ L t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T,
      L t ≤ L₀ + κ * (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹ * L s))
    (hvalue : ∀ t ∈ Icc (0 : ℝ) T, U t ≤ V₀ + B * (∫ s in (0 : ℝ)..t, L s)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      U t + L t ≤ V₀ + (B + 1) * volterraGradientBound L₀ κ := by
  have hgrad := singular_volterra_uniform_bound_on hc hT₀ hT₁ hL₀ hκ hL hbound
  have hK := volterraGradientBound_nonneg hL₀ hκ
  intro t ht
  have hi : IntervalIntegrable L volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1 (hc.mono (Icc_subset_Icc le_rfl ht.2))
  have hint : (∫ s in (0 : ℝ)..t, L s) ≤ volterraGradientBound L₀ κ := by
    have h := intervalIntegral.integral_mono_on ht.1 hi
      (intervalIntegral.intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => volterraGradientBound L₀ κ) volume 0 t)
      (fun s hs => hgrad s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    have hmul := mul_le_mul_of_nonneg_right (ht.2.trans hT₁) hK
    exact h.trans (by simpa using hmul)
  have hv := (hvalue t ht).trans (add_le_add_left (mul_le_mul_of_nonneg_left hint hB) V₀)
  have hg := hgrad t ht
  nlinarith

/-- A strictly positive restart radius, independent of the existing endpoint. -/
def volterraC1Radius (V₀ B L₀ κ : ℝ) : ℝ :=
  1 + V₀ + (B + 1) * volterraGradientBound L₀ κ

theorem volterraC1Radius_pos {V₀ B L₀ κ : ℝ}
    (hV₀ : 0 ≤ V₀) (hB : 0 ≤ B) (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ) :
    0 < volterraC1Radius V₀ B L₀ κ := by
  have hK := volterraGradientBound_nonneg hL₀ hκ
  unfold volterraC1Radius
  positivity

theorem value_gradient_lt_fixed_radius_on {U L : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn L (Icc (0 : ℝ) T)) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    {V₀ B L₀ κ : ℝ} (hB : 0 ≤ B) (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ L t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T,
      L t ≤ L₀ + κ * (∫ s in (0 : ℝ)..t, (Real.sqrt (t-s))⁻¹ * L s))
    (hvalue : ∀ t ∈ Icc (0 : ℝ) T, U t ≤ V₀ + B * (∫ s in (0 : ℝ)..t, L s)) :
    ∀ t ∈ Icc (0 : ℝ) T, U t + L t < volterraC1Radius V₀ B L₀ κ := by
  intro t ht
  have h := value_gradient_uniform_bound_on hc hT₀ hT₁ hB hL₀ hκ hL hbound hvalue t ht
  unfold volterraC1Radius
  linarith

end KM.Analysis
