import Mathlib

/-! Local incentive calculation from `lem:actuator`, TeX lines 1349–1367.
This does not yet construct types, states, priors, or full actuators. -/
namespace KM

/-- The probability of high is p; high-minus-low payoff is d.
Both supported actions must maximize. Ties allow arbitrary mixing. -/
def BinaryBestResponse (p d : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ (0 < p → 0 ≤ d) ∧ (p < 1 → d ≤ 0)

def clip01 (x : ℝ) : ℝ := max 0 (min x 1)

/-- The controller/output gate has its claimed value at every equilibrium,
including every possible mixture at an indifference. -/
theorem gate_output_eq_clip {ell y z : ℝ}
    (controller : BinaryBestResponse y (ell - z))
    (output : BinaryBestResponse z (y - 1 / 2)) :
    z = clip01 ell := by
  rcases controller with ⟨hy0, hy1, hyhigh, hylow⟩
  rcases output with ⟨hz0, hz1, hzhigh, hzlow⟩
  by_cases hz : z = 0
  · subst z
    have hyhalf := hzlow (by norm_num)
    have hell := hylow (by linarith)
    have hell0 : ell ≤ 0 := by linarith
    simp [clip01, min_eq_left (show ell ≤ 1 by linarith), max_eq_left hell0]
  by_cases hz' : z = 1
  · subst z
    have hyhalf := hzhigh (by norm_num)
    have hell := hyhigh (by linarith)
    have hell1 : 1 ≤ ell := by linarith
    simp [clip01, min_eq_right hell1]
  · have hzpos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
    have hzlt : z < 1 := lt_of_le_of_ne hz1 hz'
    have hyhalf0 := hzhigh hzpos
    have hyhalf1 := hzlow hzlt
    have hyhalf : y = 1 / 2 := by linarith
    have hell0 := hyhigh (by linarith)
    have hell1 := hylow (by linarith)
    have hell : ell = z := by linarith
    subst ell
    simp [clip01, min_eq_left hz1, max_eq_right hz0]

theorem probability_scaling_preserves_comparison {mass denom a b : ℝ}
    (hmass : 0 < mass) (hdenom : 0 < denom) :
    mass * a / denom ≤ mass * b / denom ↔ a ≤ b := by
  rw [div_le_div_iff_of_pos_right hdenom, mul_le_mul_iff_right₀ hmass]

#print axioms gate_output_eq_clip
#print axioms probability_scaling_preserves_comparison
end KM
