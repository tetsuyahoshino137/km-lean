import KM.ParabolicClassicalExistence
import KM.ParabolicFeedback

/-! Extract total-time functions and actual derivative bounds from the
constructed C1 path. Endpoint extension does not change any value or
derivative statement on [0,1]. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis.ParabolicTransport
open scoped BoundedContinuousFunction NNReal Topology ContDiff

local instance actualDataHessianNormedAddCommGroup (d : ℕ) :
    NormedAddCommGroup (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
  ContinuousLinearMap.toNormedAddCommGroup

def forwardValue (d : ℕ) (u : C1Path (E := Space d) 1) (t : ℝ) : Space d → Space d :=
  (extendC1Path d (by norm_num) u t).val.1

def forwardTime (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u : C1Path (E := Space d) 1) (t : ℝ) : Space d → Space d :=
  parabolicTimeVector d ν f (extendC1Path d (by norm_num) u t)

@[simp] theorem forwardValue_at_mem (d : ℕ) (u : C1Path (E := Space d) 1)
    (t : Set.Icc (0 : ℝ) 1) : forwardValue d u t.val = ⇑(u t).val.1 := by
  unfold forwardValue
  rw [extendC1Path_at_mem]

@[simp] theorem forwardTime_at_mem (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u : C1Path (E := Space d) 1) (t : Set.Icc (0 : ℝ) 1) :
    forwardTime d ν f u t.val = parabolicTimeVector d ν f (u t) := by
  unfold forwardTime
  rw [extendC1Path_at_mem]

theorem forwardValue_initial (d : ℕ) (u : C1Path (E := Space d) 1)
    (u₀ : BoundedC1 (Space d)) (hi : u ⟨0,by norm_num⟩ = u₀) :
    forwardValue d u 0 = ⇑u₀.val.1 := by
  rw [show (0 : ℝ) = (⟨0,by norm_num⟩ : Set.Icc (0 : ℝ) 1).val from rfl,
    forwardValue_at_mem,hi]

theorem forwardValue_contDiff (d : ℕ) (u : C1Path (E := Space d) 1)
    (hs : ∀ t, ContDiff ℝ 2 (u t).val.1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ 2 (forwardValue d u t) := by
  change ContDiff ℝ 2 (forwardValue d u (⟨t,ht⟩ : Set.Icc (0 : ℝ) 1).val)
  rw [forwardValue_at_mem]
  exact hs ⟨t,ht⟩

theorem forwardValue_hasDerivWithinAt (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u : C1Path (E := Space d) 1)
    (hd : ∀ t x, HasDerivWithinAt (fun s : ℝ => (extendC1Path d (by norm_num) u s).val.1 x)
      (parabolicTimeVector d ν f (u t) x) (Set.Icc (0 : ℝ) 1) (t : ℝ))
    (x : Space d) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => forwardValue d u s x) (forwardTime d ν f u t x)
      (Set.Icc (0 : ℝ) 1) t := by
  change HasDerivWithinAt (fun s => forwardValue d u s x)
    (forwardTime d ν f u (⟨t,ht⟩ : Set.Icc (0 : ℝ) 1).val x) _ _
  rw [forwardTime_at_mem]
  exact hd ⟨t,ht⟩ x

/-- This algebraic identity concerns the actual Laplacian and gradient.
The preceding theorem separately identifies forwardTime as a derivative. -/
theorem forwardTime_pde (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u : C1Path (E := Space d) 1) (t : ℝ) (x : Space d) :
    forwardTime d ν f u t x =
      fderiv ℝ (forwardValue d u t) x (f (forwardValue d u t x))+
        ((ν : ℝ)^2/2) • InnerProductSpace.laplacian (forwardValue d u t) x := by
  unfold forwardTime forwardValue
  rw [parabolicTimeVector_eq]
  change ((ν : ℝ)^2/2) • InnerProductSpace.laplacian
      (extendC1Path d (by norm_num) u t).val.1 x+
      (extendC1Path d (by norm_num) u t).val.2 x
        (f ((extendC1Path d (by norm_num) u t).val.1 x)) = _
  rw [← boundedC1_gradient_eq_fderiv]
  exact add_comm _ _

/-- These explicit raw conditions are extracted from the actual bound
conclusion of exists_global_classical_mildSolution. -/
theorem forwardValue_bounds (d : ℕ) (ν : ℝ≥0) (f : Space d →ᵇ Space d)
    (u : C1Path (E := Space d) 1) {β C : ℝ} (hb : GlobalParabolicBounds d ν f u β C) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (forwardValue d u t) z‖ ≤ C) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖fderiv ℝ (fderiv ℝ (forwardValue d u t)) y-
        fderiv ℝ (fderiv ℝ (forwardValue d u t)) z‖ ≤ C*‖y-z‖^β) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖forwardTime d ν f u s z-forwardTime d ν f u t z‖ ≤ C*|s-t|^(β/2)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (forwardValue d u s) z-fderiv ℝ (forwardValue d u t) z‖ ≤ C*|s-t|^(β/2)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (fderiv ℝ (forwardValue d u s)) z-
        fderiv ℝ (fderiv ℝ (forwardValue d u t)) z‖ ≤ C*|s-t|^(β/2)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (fderiv ℝ (forwardValue d u t)) z‖ ≤ C) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t ht z
    change ‖fderiv ℝ (forwardValue d u (⟨t,ht⟩ : Set.Icc (0 : ℝ) 1).val) z‖ ≤ _
    rw [forwardValue_at_mem,← boundedC1_gradient_eq_fderiv]
    exact (hb.1 ⟨t,ht⟩ z).2.1
  · intro t ht y z
    change ‖fderiv ℝ (fderiv ℝ (forwardValue d u (⟨t,ht⟩ : Set.Icc (0 : ℝ) 1).val)) y-
      fderiv ℝ (fderiv ℝ (forwardValue d u (⟨t,ht⟩ : Set.Icc (0 : ℝ) 1).val)) z‖ ≤ _
    rw [forwardValue_at_mem,← boundedC1_gradient_eq_fderiv]
    exact (hb.2.1 ⟨t,ht⟩ y z).1
  · intro s hs t ht z
    change ‖forwardTime d ν f u (⟨s,hs⟩ : Set.Icc (0 : ℝ) 1).val z-
      forwardTime d ν f u (⟨t,ht⟩ : Set.Icc (0 : ℝ) 1).val z‖ ≤ _
    rw [forwardTime_at_mem,forwardTime_at_mem]
    exact (hb.2.2 ⟨s,hs⟩ ⟨t,ht⟩ z).2.1
  · intro s hs t ht z
    change ‖fderiv ℝ (forwardValue d u (⟨s,hs⟩ : Set.Icc (0 : ℝ) 1).val) z-
      fderiv ℝ (forwardValue d u (⟨t,ht⟩ : Set.Icc (0 : ℝ) 1).val) z‖ ≤ _
    rw [forwardValue_at_mem,forwardValue_at_mem,← boundedC1_gradient_eq_fderiv,
      ← boundedC1_gradient_eq_fderiv]
    exact (hb.2.2 ⟨s,hs⟩ ⟨t,ht⟩ z).2.2.1
  · intro s hs t ht z
    change ‖fderiv ℝ (fderiv ℝ (forwardValue d u (⟨s,hs⟩ : Set.Icc (0 : ℝ) 1).val)) z-
      fderiv ℝ (fderiv ℝ (forwardValue d u (⟨t,ht⟩ : Set.Icc (0 : ℝ) 1).val)) z‖ ≤ _
    rw [forwardValue_at_mem,forwardValue_at_mem,← boundedC1_gradient_eq_fderiv,
      ← boundedC1_gradient_eq_fderiv]
    exact (hb.2.2 ⟨s,hs⟩ ⟨t,ht⟩ z).1
  · intro t ht z
    change ‖fderiv ℝ (fderiv ℝ (forwardValue d u (⟨t,ht⟩ : Set.Icc (0 : ℝ) 1).val)) z‖ ≤ _
    rw [forwardValue_at_mem,← boundedC1_gradient_eq_fderiv]
    exact (hb.1 ⟨t,ht⟩ z).2.2.1

end KM.Analysis.ParabolicTransport
