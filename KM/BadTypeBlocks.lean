import KM.BadTypeTargets

/-! The binary target and the exact sum of bad-type output-block payoffs.
The target is a distribution on full opponent profiles, so no independence
assumption on that profile is introduced. -/
noncomputable section
namespace KM.BadTypeBlocks
open scoped BigOperators
variable {B : Type*} [Fintype B]
local instance badBlockDecidableEq (U : Type*) : DecidableEq U := Classical.decEq U

def binaryTarget (high low : B) (q : ℝ) : B → ℝ := by
  classical
  exact fun b => (if b = high then q else 0)+(if b = low then 1-q else 0)

theorem binaryTarget_probability (high low : B) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbability (binaryTarget high low q) := by
  classical
  constructor
  · intro b
    unfold binaryTarget
    split_ifs <;> linarith
  · simp only [binaryTarget,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring

theorem binaryTarget_mean (high low : B) (q : ℝ) (v : B → ℝ) :
    (∑ b, binaryTarget high low q b*v b) = q*v high+(1-q)*v low := by
  classical
  simp only [binaryTarget,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The readout may test one opponent coordinate; only its values at the
two designated full profiles matter for the target expectation. -/
theorem binaryTarget_encoding (high low : B) (q M : ℝ) (read : B → ℝ)
    (hh : read high = 1) (hl : read low = 0) :
    (∑ b, binaryTarget high low q b*(2*M*(read b-1/2))) = 2*M*(q-1/2) := by
  rw [binaryTarget_mean,hh,hl]
  ring

theorem binaryTarget_coordinate_continuous {X : Type*} [TopologicalSpace X]
    (high low : B) (q : X → ℝ) (hq : Continuous q) (b : B) :
    Continuous (fun x => binaryTarget high low (q x) b) := by
  classical
  unfold binaryTarget
  split_ifs <;> fun_prop

/-- Summing one output block per non-reference own action gives the full
reference-shifted evaluation vector, including zero for the reference. -/
theorem sum_nonreference_blocks {A : Type*} [Fintype A]
    (a₀ a : A) (w : A → ℝ) (P : ℝ) :
    (∑ b ∈ Finset.univ.erase a₀, if a = b then P*(w b-w a₀) else 0) = P*(w a-w a₀) := by
  classical
  by_cases ha : a = a₀
  · subst a
    have hz : ∀ b ∈ Finset.univ.erase a₀, (if a₀ = b then P*(w b-w a₀) else 0) = 0 := by
      intro b hb
      rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hb))]
    rw [Finset.sum_congr rfl hz]
    simp
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      rw [if_neg (Ne.symm hba)]
    · simp [ha]

#print axioms binaryTarget_encoding
#print axioms sum_nonreference_blocks
end KM.BadTypeBlocks
