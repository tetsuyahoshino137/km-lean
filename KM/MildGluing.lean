import KM.HeatRestart
import KM.MildGradientBounds

/-! Restriction and concatenation of actual continuous mild solutions. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

/-- The continuous endpoint extension used only to write total functions of time. -/
def extendC1Path (d : ℕ) {T : ℝ} (hT : 0 ≤ T) (u : C1Path (E := Space d) T)
    (s : ℝ) : BoundedC1 (Space d) := u (Set.projIcc 0 T hT s)

theorem extendC1Path_continuous (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) : Continuous (extendC1Path d hT u) :=
  u.continuous.comp continuous_projIcc

@[simp] theorem extendC1Path_at_mem (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u : C1Path (E := Space d) T) (t : Set.Icc (0 : ℝ) T) :
    extendC1Path d hT u t.val = u t := by
  unfold extendC1Path
  rw [Set.projIcc_of_mem hT t.property]

def restrictC1Path (d : ℕ) {S T : ℝ} (hST : S ≤ T) (u : C1Path (E := Space d) T) :
    C1Path (E := Space d) S where
  toFun t := u ⟨t.val,t.property.1,t.property.2.trans hST⟩
  continuous_toFun := u.continuous.comp (continuous_subtype_val.subtype_mk _)

theorem forwardKernel_congr_at (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F G : ℝ → Space d →ᵇ Space d) (hF : ∀ s,UniformContinuous (F s))
    (hG : ∀ s,UniformContinuous (G s)) {t s : ℝ} (h : F s = G s) :
    forwardKernel d ν hν F hF t s = forwardKernel d ν hν G hG t s := by
  unfold forwardKernel duhamelKernel
  split_ifs with hs
  · simp only [sub_sub_cancel]
    congr 1
  · rfl

theorem duhamel_congr_on (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (F G : ℝ → Space d →ᵇ Space d) (hF : ∀ s,UniformContinuous (F s))
    (hG : ∀ s,UniformContinuous (G s)) {t : ℝ} (ht : 0 ≤ t)
    (h : Set.EqOn F G (Set.Icc 0 t)) : duhamel d ν hν F hF t = duhamel d ν hν G hG t := by
  rw [duhamel_eq_forwardIntegral,duhamel_eq_forwardIntegral]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  exact forwardKernel_congr_at d ν hν F G hF hG (h hs)

/-- The C1-valued mild equation at a time in the existing interval. -/
theorem mildSolution_c1_eq (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) (t : Set.Icc (0 : ℝ) T) :
    u t = heatC1 d ν (Real.toNNReal t.val) u0 + nonlinearDuhamel d ν hν f hLip hT u t.val :=
  congrArg (fun w : C1Path (E := Space d) T => w t)
    ((isMildSolution_iff_fixedPoint d ν hν f hLip hT u0 u).mp hu).symm

theorem isMildSolution_of_c1_eq (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ} (hT : 0 ≤ T)
    (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (h : ∀ t, u t = heatC1 d ν (Real.toNNReal t.val) u0 + nonlinearDuhamel d ν hν f hLip hT u t.val) :
    IsMildSolution d ν f hLip hT u0 u := by
  apply (isMildSolution_iff_fixedPoint d ν hν f hLip hT u0 u).mpr
  apply ContinuousMap.ext
  intro t
  exact (h t).symm

theorem restrictC1Path_mild (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {S T : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip (hS.trans hST) u0 u) :
    IsMildSolution d ν f hLip hS u0 (restrictC1Path d hST u) := by
  apply isMildSolution_of_c1_eq d ν hν f hLip hS u0 _
  intro t
  have ht : t.val ∈ Set.Icc (0 : ℝ) T := ⟨t.property.1,t.property.2.trans hST⟩
  have heq := mildSolution_c1_eq d ν hν f hLip (hS.trans hST) u0 u hu ⟨t.val,ht⟩
  change u ⟨t.val,ht⟩ = _
  rw [heq]
  congr 1
  apply duhamel_congr_on d ν hν _ _ _ _ t.property.1
  intro s hs
  have hsS : s ∈ Set.Icc (0 : ℝ) S := ⟨hs.1,hs.2.trans t.property.2⟩
  have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1,hsS.2.trans hST⟩
  change nonlinearMap f (u (Set.projIcc 0 T (hS.trans hST) s)) =
    nonlinearMap f (restrictC1Path d hST u (Set.projIcc 0 S hS s))
  rw [Set.projIcc_of_mem (hS.trans hST) hsT,Set.projIcc_of_mem hS hsS]
  rfl

/-- Two adjacent paths are glued as actual C1 functions; their common
endpoint is the only compatibility needed for time continuity. -/
def glueC1Path (d : ℕ) {T H : ℝ} (hT : 0 ≤ T) (hH : 0 ≤ H)
    (u : C1Path (E := Space d) T) (v : C1Path (E := Space d) H)
    (hjoin : u ⟨T,hT,le_rfl⟩ = v ⟨0,le_rfl,hH⟩) : C1Path (E := Space d) (T+H) where
  toFun t := if t.val ≤ T then extendC1Path d hT u t.val else extendC1Path d hH v (t.val-T)
  continuous_toFun := by
    have hc : Continuous (fun s : ℝ => if s ≤ T then extendC1Path d hT u s else
        extendC1Path d hH v (s-T)) :=
      (extendC1Path_continuous d hT u).if_le
        ((extendC1Path_continuous d hH v).comp (continuous_id.sub continuous_const))
        continuous_id continuous_const (by
          intro s hs
          subst s
          simpa only [sub_self,extendC1Path,Set.projIcc_of_mem hT (show T ∈ Set.Icc 0 T from ⟨hT,le_rfl⟩),
            Set.projIcc_of_mem hH (show (0 : ℝ) ∈ Set.Icc 0 H from ⟨le_rfl,hH⟩)] using hjoin)
    exact hc.comp continuous_subtype_val

theorem glueC1Path_left (d : ℕ) {T H : ℝ} (hT : 0 ≤ T) (hH : 0 ≤ H)
    (u : C1Path (E := Space d) T) (v : C1Path (E := Space d) H)
    (hjoin : u ⟨T,hT,le_rfl⟩ = v ⟨0,le_rfl,hH⟩) (t : Set.Icc (0 : ℝ) T) :
    glueC1Path d hT hH u v hjoin ⟨t.val,t.property.1,t.property.2.trans (le_add_of_nonneg_right hH)⟩ = u t := by
  change (if t.val ≤ T then _ else _) = _
  rw [if_pos t.property.2,extendC1Path_at_mem]

theorem glueC1Path_right (d : ℕ) {T H : ℝ} (hT : 0 ≤ T) (hH : 0 ≤ H)
    (u : C1Path (E := Space d) T) (v : C1Path (E := Space d) H)
    (hjoin : u ⟨T,hT,le_rfl⟩ = v ⟨0,le_rfl,hH⟩) (t : Set.Icc (0 : ℝ) H) :
    glueC1Path d hT hH u v hjoin
      ⟨T+t.val,add_nonneg hT t.property.1,add_le_add_left t.property.2 T⟩ = v t := by
  change (if T+t.val ≤ T then _ else _) = _
  by_cases hz : t.val = 0
  · have heq : t = ⟨0,le_rfl,hH⟩ := Subtype.ext hz
    subst t
    simpa only [add_zero,if_pos le_rfl,extendC1Path,
      Set.projIcc_of_mem hT (show T ∈ Set.Icc 0 T from ⟨hT,le_rfl⟩)] using hjoin
  · have hp : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm hz)
    rw [if_neg (by linarith),add_sub_cancel_left]
    exact extendC1Path_at_mem d hH v t

theorem extendedForcing_glue_left (d : ℕ) (f : Space d →ᵇ Space d)
    {L : ℝ≥0} (hLip : LipschitzWith L f) {T H : ℝ} (hT : 0 ≤ T) (hH : 0 ≤ H)
    (u : C1Path (E := Space d) T) (v : C1Path (E := Space d) H)
    (hjoin : u ⟨T,hT,le_rfl⟩ = v ⟨0,le_rfl,hH⟩) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    extendedForcing d f hLip (add_nonneg hT hH) (glueC1Path d hT hH u v hjoin) s =
      extendedForcing d f hLip hT u s := by
  change nonlinearMap f (glueC1Path d hT hH u v hjoin
    (Set.projIcc 0 (T+H) (add_nonneg hT hH) s)) = nonlinearMap f (u (Set.projIcc 0 T hT s))
  have hsall : s ∈ Set.Icc 0 (T+H) := ⟨hs.1,hs.2.trans (le_add_of_nonneg_right hH)⟩
  rw [Set.projIcc_of_mem _ hsall,Set.projIcc_of_mem _ hs]
  congr 1
  exact glueC1Path_left d hT hH u v hjoin ⟨s,hs⟩

theorem extendedForcing_glue_right (d : ℕ) (f : Space d →ᵇ Space d)
    {L : ℝ≥0} (hLip : LipschitzWith L f) {T H : ℝ} (hT : 0 ≤ T) (hH : 0 ≤ H)
    (u : C1Path (E := Space d) T) (v : C1Path (E := Space d) H)
    (hjoin : u ⟨T,hT,le_rfl⟩ = v ⟨0,le_rfl,hH⟩) {s : ℝ} (hs : s ∈ Set.Icc 0 H) :
    extendedForcing d f hLip (add_nonneg hT hH) (glueC1Path d hT hH u v hjoin) (T+s) =
      extendedForcing d f hLip hH v s := by
  change nonlinearMap f (glueC1Path d hT hH u v hjoin
    (Set.projIcc 0 (T+H) (add_nonneg hT hH) (T+s))) = nonlinearMap f (v (Set.projIcc 0 H hH s))
  have hsall : T+s ∈ Set.Icc 0 (T+H) := ⟨add_nonneg hT hs.1,add_le_add_left hs.2 T⟩
  rw [Set.projIcc_of_mem _ hsall,Set.projIcc_of_mem _ hs]
  congr 1
  exact glueC1Path_right d hT hH u v hjoin ⟨s,hs⟩

/-- Concatenating two actual mild solutions gives one actual mild solution.
The proof uses the proved Duhamel restart identity, not an assumed flow law. -/
theorem glueC1Path_mild (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T H : ℝ}
    (hT : 0 ≤ T) (hH : 0 ≤ H) (u0 : BoundedC1 (Space d))
    (u : C1Path (E := Space d) T) (v : C1Path (E := Space d) H)
    (hu : IsMildSolution d ν f hLip hT u0 u)
    (hv : IsMildSolution d ν f hLip hH (u ⟨T,hT,le_rfl⟩) v)
    (hjoin : u ⟨T,hT,le_rfl⟩ = v ⟨0,le_rfl,hH⟩) :
    IsMildSolution d ν f hLip (add_nonneg hT hH) u0 (glueC1Path d hT hH u v hjoin) := by
  let w := glueC1Path d hT hH u v hjoin
  apply isMildSolution_of_c1_eq d ν hν f hLip (add_nonneg hT hH) u0 w
  intro t
  by_cases htT : t.val ≤ T
  · have ht : t.val ∈ Set.Icc 0 T := ⟨t.property.1,htT⟩
    have hw : w t = u ⟨t.val,ht⟩ := glueC1Path_left d hT hH u v hjoin ⟨t.val,ht⟩
    rw [hw,mildSolution_c1_eq d ν hν f hLip hT u0 u hu ⟨t.val,ht⟩]
    congr 1
    apply duhamel_congr_on d ν hν _ _ _ _ t.property.1
    intro s hs
    exact (extendedForcing_glue_left d f hLip hT hH u v hjoin
      (show s ∈ Set.Icc 0 T from ⟨hs.1,hs.2.trans htT⟩)).symm
  · have hr : 0 ≤ t.val-T := sub_nonneg.mpr (le_of_not_ge htT)
    have hrH : t.val-T ≤ H := by linarith [t.property.2]
    have heqt : T+(t.val-T) = t.val := by ring
    have hw : w t = v ⟨t.val-T,hr,hrH⟩ := by
      have h := glueC1Path_right d hT hH u v hjoin ⟨t.val-T,hr,hrH⟩
      simpa only [heqt] using h
    rw [hw,mildSolution_c1_eq d ν hν f hLip hH (u ⟨T,hT,le_rfl⟩) v hv ⟨t.val-T,hr,hrH⟩,
      mildSolution_c1_eq d ν hν f hLip hT u0 u hu ⟨T,hT,le_rfl⟩,heatC1_add,heatC1_semigroup]
    have hnn : Real.toNNReal (t.val-T)+Real.toNNReal T = Real.toNNReal t.val := by
      apply NNReal.eq
      simp only [NNReal.coe_add,Real.coe_toNNReal _ hr,Real.coe_toNNReal _ hT,
        Real.coe_toNNReal _ t.property.1]
      ring
    dsimp only
    rw [hnn,add_assoc]
    congr 1
    change heatC1 d ν (Real.toNNReal (t.val-T))
      (duhamel d ν hν (extendedForcing d f hLip hT u) _ T) +
      duhamel d ν hν (extendedForcing d f hLip hH v) _ (t.val-T) =
      duhamel d ν hν (extendedForcing d f hLip (add_nonneg hT hH) w) _ t.val
    have hrestart := duhamel_restart d ν hν _
      (extendedForcing_continuous d f hLip (add_nonneg hT hH) w)
      (extendedForcing_uniformContinuous d f hLip (add_nonneg hT hH) w)
      (extendedForcing_bound d f hLip (add_nonneg hT hH) w) hT hr
    rw [heqt] at hrestart
    rw [hrestart]
    congr 1
    · congr 1
      apply duhamel_congr_on d ν hν _ _ _ _ hT
      intro s hs
      exact (extendedForcing_glue_left d f hLip hT hH u v hjoin hs).symm
    · apply duhamel_congr_on d ν hν _ _ _ _ hr
      intro s hs
      exact (extendedForcing_glue_right d f hLip hT hH u v hjoin
        (show s ∈ Set.Icc 0 H from ⟨hs.1,hs.2.trans hrH⟩)).symm

#print axioms glueC1Path_mild
#print axioms restrictC1Path_mild
#print axioms glueC1Path
end KM.Analysis
