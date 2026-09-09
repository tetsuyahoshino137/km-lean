import KM.PayoffApproximation

/-! The source's finite bad-type binary target, constructed from the
actual continuous evaluation vector on the fixed compact strategy space. -/
noncomputable section
namespace KM
open scoped BigOperators
variable {X B : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype B]

/-- The scale is chosen from the fixed evaluation map, before any later
actuator precision. All targets are strictly between zero and one. -/
theorem exists_bad_type_targets (w : X → B → ℝ) (hw : ∀ b, Continuous (fun x => w x b))
    (b₀ : B) :
    ∃ (M : ℝ) (q : X → B → ℝ), 0 < M ∧
      (∀ x b, 1+|w x b-w x b₀| < M) ∧
      (∀ b, Continuous (fun x => q x b)) ∧
      (∀ x b, 0 < q x b ∧ q x b < 1) ∧
      (∀ x b, 2*M*(q x b-1/2) = w x b-w x b₀) := by
  classical
  let D : X → B → ℝ := fun x b => w x b-w x b₀
  have hD : Continuous D := continuous_pi fun b => (hw b).sub (hw b₀)
  obtain ⟨C,hC,hb⟩ := (isCompact_univ.image hD).isBounded.exists_pos_norm_le
  have hd (x : X) (b : B) : |D x b| ≤ C := by
    have hn : ‖D x‖ ≤ C := hb _ ⟨x,Set.mem_univ x,rfl⟩
    exact (norm_le_pi_norm (D x) b).trans hn
  let M := C+2
  have hM : 0 < M := by dsimp only [M]; linarith
  let q : X → B → ℝ := fun x b => (D x b+M)/(2*M)
  refine ⟨M,q,hM,?_,?_,?_,?_⟩
  · intro x b
    have := hd x b
    dsimp only [D,M] at *
    linarith
  · intro b
    exact (((hw b).sub (hw b₀)).add continuous_const).div_const _
  · intro x b
    have hlo := (abs_le.mp (hd x b)).1
    have hhi := (abs_le.mp (hd x b)).2
    have hpos : 0 < 2*M := by positivity
    constructor
    · apply div_pos _ hpos
      dsimp only [M] at *
      linarith
    · apply (div_lt_one hpos).mpr
      dsimp only [M] at *
      linarith
  · intro x b
    dsimp only [q]
    field_simp
    ring

#print axioms exists_bad_type_targets
end KM
