import KM.V3.RuleAverages
import KM.V3.ComparisonForward

noncomputable section

open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem ruleIdentitiesStatement_proved : D.RuleIdentitiesStatement := by
  intro h σ ξ
  refine ⟨D.averageRule_eq_Z h σ ξ, ?_, D.Z_eq_cumulative σ ξ⟩
  intro c
  let ev : Comparison.Vec (Coord A) →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ => ℝ) c
  have he := Comparison.terminalSumStatement_proved (D := Coord A)
    (Geometry.P (A := A)) D.N D.J D.N_pos D.J_pos D.nu (D.rules h σ) ξ
  change ev (Comparison.partialSum D.nu (D.rules h σ) (le_refl D.N) ξ) = _
  rw [he, map_add, map_smul, map_sum]
  change Comparison.averageRule (D.rules h σ) ξ c +
    (D.nu / Real.sqrt D.N) * (∑ k, Comparison.gridPoint (ξ k) c) = _
  rw [D.averageRule_eq_Z]
  unfold X W
  congr 1
  have grid (k : Fin D.N) : Comparison.gridPoint (ξ k) c = 2 * signal (ξ k c) - 1 := by
    simp [Comparison.gridPoint, signal]
    ring
  simp_rw [grid]
  ring

end KM.V3.Prior.Data
