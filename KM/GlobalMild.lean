import KM.MildGluing

/-! Finite continuation to the full interval [0,1], using the actual
initial-data radius and one uniform positive restart time. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis
open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

def mildRestartTime (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d) (L : ℝ≥0)
    (u0 : BoundedC1 (Space d)) : ℝ :=
  localExistenceTime d ν ‖f‖ L (mildDataRadius d ν f u0)

theorem mildRestartTime_pos (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d) (L : ℝ≥0)
    (u0 : BoundedC1 (Space d)) : 0 < mildRestartTime d ν f L u0 :=
  localExistenceTime_pos d ν (norm_nonneg f) L.coe_nonneg (mildDataRadius_pos d ν f u0).le

theorem mildRestartTime_le_one (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d) (L : ℝ≥0)
    (u0 : BoundedC1 (Space d)) : mildRestartTime d ν f L u0 ≤ 1 :=
  (localExistenceTime_bounds d ν (norm_nonneg f) L.coe_nonneg (mildDataRadius_pos d ν f u0).le).1

/-- Every existing solution ending before time one can be continued by the
same positive amount, regardless of its existing endpoint or its construction. -/
theorem extend_mild_by_restartTime (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f) {T : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (u0 : BoundedC1 (Space d)) (u : C1Path (E := Space d) T)
    (hu : IsMildSolution d ν f hLip hT u0 u) :
    ∃ w : C1Path (E := Space d) (T+mildRestartTime d ν f L u0),
      IsMildSolution d ν f hLip (add_nonneg hT (mildRestartTime_pos d ν f L u0).le) u0 w := by
  have hr := (mildDataRadius_pos d ν f u0).le
  have hlast := (mildSolution_norm_lt_dataRadius d ν hν f hLip hT hT1 u0 u hu ⟨T,hT,le_rfl⟩).le
  obtain ⟨v,hv,hvb,hv0,hvs,hvu⟩ := exists_local_mildSolution d ν hν f hLip hr
    (u ⟨T,hT,le_rfl⟩) hlast
  have hδ := (mildRestartTime_pos d ν f L u0).le
  exact ⟨glueC1Path d hT hδ u v hv0.symm,
    glueC1Path_mild d ν hν f hLip hT hδ u0 u v hu hv hv0.symm⟩

/-- A single-point time interval contains exactly its prescribed initial datum. -/
theorem exists_mild_at_zero (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    (u0 : BoundedC1 (Space d)) :
    ∃ u : C1Path (E := Space d) 0, IsMildSolution d ν f hLip le_rfl u0 u := by
  let u : C1Path (E := Space d) 0 := ContinuousMap.const _ u0
  refine ⟨u,isMildSolution_of_c1_eq d ν hν f hLip le_rfl u0 u ?_⟩
  intro t
  have ht : t.val = 0 := le_antisymm t.property.2 t.property.1
  simp [ht,heatC1_zero,nonlinearDuhamel_zero,u]

theorem exists_mild_time_congr (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    {L : ℝ≥0} (hLip : LipschitzWith L f) {S T : ℝ} (hST : S = T)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (u0 : BoundedC1 (Space d)) :
    (∃ u : C1Path (E := Space d) S, IsMildSolution d ν f hLip hS u0 u) ↔
      (∃ u : C1Path (E := Space d) T, IsMildSolution d ν f hLip hT u0 u) := by
  subst T
  rfl

/-- Finite induction, with the same restart time at every step. The a priori
bound is invoked at each existing endpoint; no limiting maximal solution is assumed. -/
theorem exists_mild_at_nat_time (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    (u0 : BoundedC1 (Space d)) (k : ℕ) (hk : (k : ℝ)*mildRestartTime d ν f L u0 ≤ 1) :
    ∃ u : C1Path (E := Space d) ((k : ℝ)*mildRestartTime d ν f L u0),
      IsMildSolution d ν f hLip
        (mul_nonneg (Nat.cast_nonneg k) (mildRestartTime_pos d ν f L u0).le) u0 u := by
  induction k with
  | zero =>
    apply (exists_mild_time_congr d ν f hLip
      (show ((0 : ℕ) : ℝ)*mildRestartTime d ν f L u0 = 0 by simp) _ le_rfl u0).mpr
    exact exists_mild_at_zero d ν hν f hLip u0
  | succ k ih =>
    have hδ := (mildRestartTime_pos d ν f L u0).le
    have hk1 : (k : ℝ)*mildRestartTime d ν f L u0 ≤ 1 := by
      apply le_trans _ hk
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hδ
    obtain ⟨u,hu⟩ := ih hk1
    have hT := mul_nonneg (Nat.cast_nonneg k) hδ
    have hex := extend_mild_by_restartTime d ν hν f hLip hT hk1 u0 u hu
    have heq : ((k+1 : ℕ) : ℝ)*mildRestartTime d ν f L u0 =
        (k : ℝ)*mildRestartTime d ν f L u0+mildRestartTime d ν f L u0 := by push_cast; ring
    exact (exists_mild_time_congr d ν f hLip heq _ (add_nonneg hT hδ) u0).mpr hex

/-- The actual forward mild equation has a solution on the entire interval
[0,1]. All analytic and continuation inputs are proved, not passed as hypotheses. -/
theorem exists_global_mildSolution (d : ℕ) (ν : ℝ≥0) (hν : 0 < ν)
    (f : Space d →ᵇ Space d) {L : ℝ≥0} (hLip : LipschitzWith L f)
    (u0 : BoundedC1 (Space d)) :
    ∃ u : C1Path (E := Space d) 1,
      IsMildSolution d ν f hLip (by norm_num) u0 u ∧
      u ⟨0,by norm_num,by norm_num⟩ = u0 ∧
      ∀ t, c1Norm (Space d) (u t) < mildDataRadius d ν f u0 := by
  let δ := mildRestartTime d ν f L u0
  have hδ : 0 < δ := mildRestartTime_pos d ν f L u0
  let n := Nat.floor (1/δ)
  have hn : (n : ℝ)*δ ≤ 1 := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity : 0 ≤ 1/δ))
  have hn1 : 1 < (n : ℝ)*δ+δ := by
    have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (1/δ))
    simpa only [add_mul,one_mul] using h
  obtain ⟨u,hu⟩ := exists_mild_at_nat_time d ν hν f hLip u0 n hn
  have hT : 0 ≤ (n : ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  obtain ⟨w,hw⟩ := extend_mild_by_restartTime d ν hν f hLip hT hn u0 u hu
  let z := restrictC1Path d hn1.le w
  have hz : IsMildSolution d ν f hLip (by norm_num) u0 z :=
    restrictC1Path_mild d ν hν f hLip (by norm_num) hn1.le u0 w hw
  refine ⟨z,hz,mildSolution_initial d ν hν f hLip (by norm_num) u0 z hz,?_⟩
  intro t
  exact mildSolution_c1Norm_lt_dataRadius d ν hν f hLip (by norm_num) le_rfl u0 z hz t

#print axioms extend_mild_by_restartTime
#print axioms exists_global_mildSolution
end KM.Analysis
