import KM.MildOperator
import Mathlib.Topology.MetricSpace.Contracting

/-! Actual local mild solutions. Time is chosen uniformly from a radius
bound on the initial C1 norm and the fixed drift/heat constants. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

def duhamelFactor (d : ℕ) (ν : ℝ≥0) (T : ℝ) : ℝ :=
  T+2*(Real.sqrt (d : ℝ)/(ν : ℝ))*Real.sqrt T

theorem duhamelFactor_nonneg (d : ℕ) (ν : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ duhamelFactor d ν T := by unfold duhamelFactor; positivity

theorem duhamelFactor_mono (d : ℕ) (ν : ℝ≥0) {t T : ℝ} (ht : t ≤ T) :
    duhamelFactor d ν t ≤ duhamelFactor d ν T := by
  unfold duhamelFactor
  exact add_le_add ht (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by positivity))

theorem heatC1_maxNorm_le (d : ℕ) (ν t : ℝ≥0) (u : BoundedC1 (Space d)) :
    ‖heatC1 d ν t u‖ ≤ ‖u‖ := by
  rw [boundedC1_norm,boundedC1_norm]
  exact max_le_max (convolutionBCF_norm_le _ _ u.property.1) (convolutionBCF_norm_le _ _ u.property.2.1)

def initialHeatPath (d : ℕ) (ν : ℝ≥0) (T : ℝ) (u0 : BoundedC1 (Space d)) :
    C1Path (E := Space d) T where
  toFun t := heatC1 d ν (Real.toNNReal t.val) u0
  continuous_toFun := (heatC1_uniformContinuous_time d ν u0).continuous.comp
    (continuous_real_toNNReal.comp continuous_subtype_val)

theorem initialHeatPath_norm_le (d : ℕ) (ν : ℝ≥0) (T : ℝ) (u0 : BoundedC1 (Space d)) :
    ‖initialHeatPath d ν T u0‖ ≤ ‖u0‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg u0)).mpr (fun t => heatC1_maxNorm_le d ν _ u0)

theorem forcingPath_norm_le (d : ℕ) (f : Space d →ᵇ Space d) {L : ℝ≥0}
    (hLip : LipschitzWith L f) {T : ℝ} (u : C1Path (E := Space d) T) :
    ‖forcingPath f hLip u‖ ≤ ‖f‖*‖u‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖nonlinearMap f (u t)‖ ≤ _
  have hd : ‖(u t).val.2‖ ≤ ‖u‖ := by
    apply (le_max_right _ _).trans
    exact (u.norm_coe_le_norm t)
  apply (nonlinearMap_bound f (u t)).trans
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd (norm_nonneg f)

theorem nonlinearDuhamelPath_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) :
    ‖nonlinearDuhamelPath d ν hν f hLip hT u‖ ≤ duhamelFactor d ν T*‖f‖*‖u‖ := by
  apply (ContinuousMap.norm_le _ (by have hp := duhamelFactor_nonneg d ν hT; positivity)).mpr
  intro t
  change ‖nonlinearDuhamel d ν hν f hLip hT u t.val‖ ≤ _
  apply (nonlinearDuhamel_norm_le d ν hν f hLip hT u t.property.1).trans
  calc
    _ = duhamelFactor d ν t.val*‖forcingPath f hLip u‖ := rfl
    _ ≤ duhamelFactor d ν T*(‖f‖*‖u‖) :=
      mul_le_mul (duhamelFactor_mono d ν t.property.2) (forcingPath_norm_le d f hLip u)
        (norm_nonneg _) (duhamelFactor_nonneg d ν hT)
    _ = _ := by ring

theorem nonlinearDuhamelPath_dist_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u w : C1Path (E := Space d) T) {R : ℝ} (hR : ‖w‖ ≤ R) :
    dist (nonlinearDuhamelPath d ν hν f hLip hT u)
      (nonlinearDuhamelPath d ν hν f hLip hT w) ≤
      duhamelFactor d ν T*(‖f‖+(L : ℝ)*R)*dist u w := by
  have hR0 : 0 ≤ R := (norm_nonneg w).trans hR
  apply (ContinuousMap.dist_le (by have hp := duhamelFactor_nonneg d ν hT; positivity)).mpr
  intro t
  change dist (duhamel d ν hν _ _ t.val) (duhamel d ν hν _ _ t.val) ≤ _
  have hdiff (s : ℝ) : dist (extendedForcing d f hLip hT u s)
      (extendedForcing d f hLip hT w s) ≤ (‖f‖+(L : ℝ)*R)*dist u w := by
    exact (nonlinearMap_dist_le f hLip _ _ ((w.norm_coe_le_norm _).trans hR)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (by positivity))
  apply (duhamel_dist_le d ν hν _ _ (extendedForcing_continuous d f hLip hT u)
    (extendedForcing_continuous d f hLip hT w) _ _
    (extendedForcing_bound d f hLip hT u) (extendedForcing_bound d f hLip hT w)
    hdiff t.property.1).trans
  change duhamelFactor d ν t.val*((‖f‖+(L : ℝ)*R)*dist u w) ≤ _
  rw [← mul_assoc]
  gcongr
  exact duhamelFactor_mono d ν t.property.2

/-- The full, actual Duhamel map. -/
def mildMap (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν) (f : Space d →ᵇ Space d)
    {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T) : C1Path (E := Space d) T :=
  initialHeatPath d ν T u0+nonlinearDuhamelPath d ν hν f hLip hT u

theorem mildMap_norm_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T) :
    ‖mildMap d ν hν f hLip hT u0 u‖ ≤ ‖u0‖+duhamelFactor d ν T*‖f‖*‖u‖ :=
  (norm_add_le _ _).trans (add_le_add (initialHeatPath_norm_le d ν T u0)
    (nonlinearDuhamelPath_norm_le d ν hν f hLip hT u))

theorem mildMap_dist_le (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u w : C1Path (E := Space d) T) {R : ℝ} (hR : ‖w‖ ≤ R) :
    dist (mildMap d ν hν f hLip hT u0 u) (mildMap d ν hν f hLip hT u0 w) ≤
      duhamelFactor d ν T*(‖f‖+(L : ℝ)*R)*dist u w := by
  rw [mildMap,mildMap,dist_add_left]
  exact nonlinearDuhamelPath_dist_le d ν hν f hLip hT u w hR

/-- A concrete common positive time, depending only on the prescribed
initial radius and the fixed drift/heat constants. -/
def localExistenceTime (d : ℕ) (ν : ℝ≥0) (B L R : ℝ) : ℝ :=
  (4*(Real.sqrt (d : ℝ)/(ν : ℝ)+1)*(B+L*(2*R+1)+1))⁻¹ ^ 2

theorem localExistenceTime_pos (d : ℕ) (ν : ℝ≥0) {B L R : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 ≤ R) : 0 < localExistenceTime d ν B L R := by
  unfold localExistenceTime
  positivity

theorem localExistenceTime_bounds (d : ℕ) (ν : ℝ≥0) {B L R : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    localExistenceTime d ν B L R ≤ 1 ∧
    duhamelFactor d ν (localExistenceTime d ν B L R)*(B+L*(2*R+1)) ≤ 1/2 := by
  let A := Real.sqrt (d : ℝ)/(ν : ℝ)
  let H := B+L*(2*R+1)
  let q := (4*(A+1)*(H+1))⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hden : 0 < 4*(A+1)*(H+1) := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    apply (inv_le_one₀ hden).mpr
    nlinarith [mul_nonneg hA hH]
  have hq2 : q^2 ≤ q := by nlinarith
  have heq : 2*(A+1)*q*(H+1) = 1/2 := by
    dsimp [q]
    field_simp
    <;> ring
  change q^2 ≤ 1 ∧ (q^2+2*A*Real.sqrt (q^2))*H ≤ 1/2
  rw [Real.sqrt_sq hq]
  refine ⟨hq2.trans hq1,?_⟩
  calc
    (q^2+2*A*q)*H ≤ (q+2*A*q)*H := mul_le_mul_of_nonneg_right
      (add_le_add_right hq2 _) hH
    _ ≤ 2*(A+1)*q*(H+1) := by nlinarith [mul_nonneg hq hH,mul_nonneg hA hq]
    _ = 1/2 := heq

/-- The actual mild map sends a fixed closed ball to itself. Its radius is
2 R+1 for every initial datum of norm at most R. -/
theorem mildMap_maps_ball (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {R : ℝ} (hR : 0 ≤ R)
    (u0 : BoundedC1 (Space d)) (hu0 : ‖u0‖ ≤ R)
    (u : C1Path (E := Space d) (localExistenceTime d ν ‖f‖ L R))
    (hu : ‖u‖ ≤ 2*R+1) :
    ‖mildMap d ν hν f hLip
      (localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le u0 u‖ ≤ 2*R+1 := by
  have hT := (localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le
  have hs := (localExistenceTime_bounds d ν (norm_nonneg f) L.coe_nonneg hR).2
  have hfac := duhamelFactor_nonneg d ν hT
  have hBsum : ‖f‖ ≤ ‖f‖+(L : ℝ)*(2*R+1) := le_add_of_nonneg_right (by positivity)
  have hb : duhamelFactor d ν (localExistenceTime d ν ‖f‖ L R)*‖f‖ ≤ 1/2 := by
    exact (mul_le_mul_of_nonneg_left hBsum hfac).trans hs
  calc
    _ ≤ ‖u0‖+duhamelFactor d ν (localExistenceTime d ν ‖f‖ L R)*‖f‖*‖u‖ :=
      mildMap_norm_le d ν hν f hLip hT u0 u
    _ ≤ R+(1/2)*(2*R+1) := by gcongr
    _ ≤ 2*R+1 := by linarith

/-- No contraction hypothesis is passed in: the factor one half follows
from the selected time and the proved Duhamel estimates. -/
theorem mildMap_contraction_on_ball (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {R : ℝ} (hR : 0 ≤ R)
    (u0 : BoundedC1 (Space d))
    (u w : C1Path (E := Space d) (localExistenceTime d ν ‖f‖ L R))
    (hw : ‖w‖ ≤ 2*R+1) :
    dist (mildMap d ν hν f hLip
      (localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le u0 u)
      (mildMap d ν hν f hLip
      (localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le u0 w) ≤
      (1/2)*dist u w := by
  apply (mildMap_dist_le d ν hν f hLip _ u0 u w hw).trans
  exact mul_le_mul_of_nonneg_right
    (localExistenceTime_bounds d ν (norm_nonneg f) L.coe_nonneg hR).2 dist_nonneg

/-- A genuine local fixed point of the actual mild equation, with one
positive time valid simultaneously for every datum in the prescribed ball. -/
theorem exists_local_mild_fixedPoint (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {R : ℝ} (hR : 0 ≤ R) (u0 : BoundedC1 (Space d)) (hu0 : ‖u0‖ ≤ R) :
    ∃ u : C1Path (E := Space d) (localExistenceTime d ν ‖f‖ L R),
      ‖u‖ ≤ 2*R+1 ∧ mildMap d ν hν f hLip
        (localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le u0 u = u := by
  let T := localExistenceTime d ν ‖f‖ L R
  let S := {u : C1Path (E := Space d) T | ‖u‖ ≤ 2*R+1}
  have hSc : IsClosed S := isClosed_le continuous_norm continuous_const
  letI localMildComplete : CompleteSpace S := hSc.completeSpace_coe
  letI localMildNonempty : Nonempty S := ⟨⟨0,by simp only [S,Set.mem_setOf_eq,norm_zero]; positivity⟩⟩
  let F : S → S := fun u => ⟨mildMap d ν hν f hLip
    (localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le u0 u.val,
    mildMap_maps_ball d ν hν f hLip hR u0 hu0 u.val u.property⟩
  have hFc : ContractingWith (1/2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun u w => ?_)⟩
    change dist (mildMap d ν hν f hLip _ u0 u.val)
      (mildMap d ν hν f hLip _ u0 w.val) ≤ ((1/2 : ℝ≥0) : ℝ)*dist u.val w.val
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      mildMap_contraction_on_ball d ν hν f hLip hR u0 u.val w.val w.property
  let u := hFc.fixedPoint F
  refine ⟨u.val,u.property,?_⟩
  exact congrArg Subtype.val hFc.fixedPoint_isFixedPt

/-- The forward mild equation, stated on the actual value functions. The
endpoint projection only extends the path outside its time interval; it equals
the identity everywhere used by the integral when 0 ≤ t ≤ T. -/
def IsMildSolution (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T, (u t).val.1 =
    convolutionBCF (gaussianLaw d ν (Real.toNNReal t.val)) u0.val.1 u0.property.1 +
    ∫ s in (0 : ℝ)..t.val,
      convolutionBCF (gaussianLaw d ν (Real.toNNReal (t.val-s)))
        (nonlinearMap f (u (Set.projIcc 0 T hT s)))
        (nonlinearMap_uniformContinuous f hLip (u (Set.projIcc 0 T hT s)))

theorem mildMap_value (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T) (t : Set.Icc (0 : ℝ) T) :
    (mildMap d ν hν f hLip hT u0 u t).val.1 =
    convolutionBCF (gaussianLaw d ν (Real.toNNReal t.val)) u0.val.1 u0.property.1 +
    ∫ s in (0 : ℝ)..t.val,
      convolutionBCF (gaussianLaw d ν (Real.toNNReal (t.val-s)))
        (nonlinearMap f (u (Set.projIcc 0 T hT s)))
        (nonlinearMap_uniformContinuous f hLip (u (Set.projIcc 0 T hT s))) := by
  change (heatC1 d ν (Real.toNNReal t.val) u0).val.1+
    (nonlinearDuhamel d ν hν f hLip hT u t.val).val.1 = _
  rw [nonlinearDuhamel_value d ν hν f hLip hT u t.property.1]
  rfl

/-- Equality of value functions already determines the derivative component,
since BoundedC1 contains the actual Fréchet derivative. -/
theorem isMildSolution_iff_fixedPoint (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T) :
    IsMildSolution d ν f hLip hT u0 u ↔ mildMap d ν hν f hLip hT u0 u = u := by
  constructor
  · intro h
    apply ContinuousMap.ext
    intro t
    apply boundedC1_ext_value
    exact (mildMap_value d ν hν f hLip hT u0 u t).trans (h t).symm
  · intro h t
    calc
      (u t).val.1 = (mildMap d ν hν f hLip hT u0 u t).val.1 :=
        congrArg (fun w : C1Path (E := Space d) T => (w t).val.1) h.symm
      _ = _ := mildMap_value d ν hν f hLip hT u0 u t

theorem mildSolution_initial (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) : u ⟨0,le_rfl,hT⟩ = u0 := by
  have h := (isMildSolution_iff_fixedPoint d ν hν f hLip hT u0 u).mp hu
  have h0 := congrArg (fun w : C1Path (E := Space d) T => w ⟨0,le_rfl,hT⟩) h
  simpa [mildMap,initialHeatPath,nonlinearDuhamelPath,nonlinearDuhamel,duhamel,
    heatC1_zero] using h0.symm

theorem local_mildSolution_unique_in_ball (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {R : ℝ} (hR : 0 ≤ R)
    (u0 : BoundedC1 (Space d))
    (u w : C1Path (E := Space d) (localExistenceTime d ν ‖f‖ L R))
    (hw : ‖w‖ ≤ 2*R+1)
    (huM : IsMildSolution d ν f hLip
      (localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le u0 u)
    (hwM : IsMildSolution d ν f hLip
      (localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le u0 w) : u = w := by
  have h := mildMap_contraction_on_ball d ν hν f hLip hR u0 u w hw
  rw [(isMildSolution_iff_fixedPoint d ν hν f hLip _ u0 u).mp huM,
    (isMildSolution_iff_fixedPoint d ν hν f hLip _ u0 w).mp hwM] at h
  apply dist_eq_zero.mp
  linarith [dist_nonneg (x := u) (y := w)]

/-- The actual local mild solution, including its initial condition and the
paper's sum-norm bound. The factor two explicitly compares that norm with the
maximum norm used by the complete path space. -/
theorem exists_local_mildSolution (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {R : ℝ} (hR : 0 ≤ R) (u0 : BoundedC1 (Space d)) (hu0 : ‖u0‖ ≤ R) :
    ∃ u : C1Path (E := Space d) (localExistenceTime d ν ‖f‖ L R),
      IsMildSolution d ν f hLip
        (localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le u0 u ∧
      ‖u‖ ≤ 2*R+1 ∧
      u ⟨0,le_rfl,(localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le⟩ = u0 ∧
      (∀ t, c1Norm (Space d) (u t) ≤ 2*(2*R+1)) ∧
      ∀ w, IsMildSolution d ν f hLip
        (localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg hR).le u0 w → w = u := by
  obtain ⟨u,hu,hfix⟩ := exists_local_mild_fixedPoint d ν hν f hLip hR u0 hu0
  have hM := (isMildSolution_iff_fixedPoint d ν hν f hLip _ u0 u).mpr hfix
  refine ⟨u,hM,hu,mildSolution_initial d ν hν f hLip _ u0 u hM,?_,?_⟩
  · intro t
    exact (c1Norm_le_two_norm (Space d) (u t)).trans
      (mul_le_mul_of_nonneg_left ((u.norm_coe_le_norm t).trans hu) (by norm_num))
  · intro w hw
    exact local_mildSolution_unique_in_ball d ν hν f hLip hR u0 w u hu hw hM

#print axioms isMildSolution_iff_fixedPoint
#print axioms exists_local_mildSolution
#print axioms localExistenceTime_bounds
#print axioms exists_local_mild_fixedPoint
#print axioms nonlinearDuhamelPath_dist_le
#print axioms mildMap_norm_le
end KM.Analysis
