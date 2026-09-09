import Mathlib

/-! Exact mass algebra for composing a scalar compiler with a common-label
output extension. These are arithmetic identities, not a claim that a
particular elaboration layout already satisfies them. -/
noncomputable section
namespace KM.QuantileActuatorMass

def baseNormalizer (a : ℕ) (ρ : ℝ) : ℝ := 1+((a+1 : ℕ) : ℝ)*ρ

def extensionNormalizer (a b : ℕ) (ρ varpi : ℝ) : ℝ :=
  1+(b : ℝ)*(ρ/baseNormalizer a ρ)+varpi/baseNormalizer a ρ

def combinedNormalizer (a b : ℕ) (ρ varpi : ℝ) : ℝ :=
  1+((a+1+b : ℕ) : ℝ)*ρ+varpi

theorem baseNormalizer_pos (a : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < baseNormalizer a ρ := by
  unfold baseNormalizer
  positivity

theorem extensionNormalizer_pos (a b : ℕ) {ρ varpi : ℝ} (hρ : 0 < ρ) (hv : 0 < varpi) :
    0 < extensionNormalizer a b ρ varpi := by
  unfold extensionNormalizer
  have hW := baseNormalizer_pos a hρ
  positivity

theorem combinedNormalizer_pos (a b : ℕ) {ρ varpi : ℝ} (hρ : 0 < ρ) (hv : 0 < varpi) :
    0 < combinedNormalizer a b ρ varpi := by
  unfold combinedNormalizer
  positivity

/-- Two consecutive probability normalizations give precisely one common
normalizer, with the original raw mass still equal to one. -/
theorem normalizers_mul (a b : ℕ) {ρ varpi : ℝ} (hρ : 0 < ρ) :
    baseNormalizer a ρ*extensionNormalizer a b ρ varpi = combinedNormalizer a b ρ varpi := by
  have hW : baseNormalizer a ρ ≠ 0 := ne_of_gt (baseNormalizer_pos a hρ)
  unfold extensionNormalizer combinedNormalizer
  field_simp
  simp only [baseNormalizer,Nat.cast_add,Nat.cast_one]
  ring

theorem original_mass_normalized (a b : ℕ) (ρ varpi p : ℝ) :
    (p/baseNormalizer a ρ)/extensionNormalizer a b ρ varpi =
      p/(baseNormalizer a ρ*extensionNormalizer a b ρ varpi) := by
  rw [div_div]

theorem original_mass_combined (a b : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (varpi p : ℝ) :
    (p/baseNormalizer a ρ)/extensionNormalizer a b ρ varpi = p/combinedNormalizer a b ρ varpi := by
  rw [original_mass_normalized,normalizers_mul a b hρ]

theorem output_mass_normalized (a b Θ : ℕ) (ρ varpi : ℝ) :
    ((varpi/baseNormalizer a ρ)/(Θ : ℝ))/extensionNormalizer a b ρ varpi =
      (varpi/(Θ : ℝ))/(baseNormalizer a ρ*extensionNormalizer a b ρ varpi) := by
  simp only [div_div]
  congr 1
  ring

theorem output_mass_combined (a b Θ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (varpi : ℝ) :
    ((varpi/baseNormalizer a ρ)/(Θ : ℝ))/extensionNormalizer a b ρ varpi =
      (varpi/(Θ : ℝ))/combinedNormalizer a b ρ varpi := by
  rw [output_mass_normalized,normalizers_mul a b hρ]

theorem total_output_mass_normalized (a b : ℕ) (ρ varpi : ℝ) :
    (varpi/baseNormalizer a ρ)/extensionNormalizer a b ρ varpi =
      varpi/(baseNormalizer a ρ*extensionNormalizer a b ρ varpi) :=
  original_mass_normalized a b ρ varpi varpi

theorem total_output_mass_combined (a b : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (varpi : ℝ) :
    (varpi/baseNormalizer a ρ)/extensionNormalizer a b ρ varpi =
      varpi/combinedNormalizer a b ρ varpi :=
  original_mass_combined a b hρ varpi varpi

def chosenInternalMass (a b : ℕ) (τ : ℝ) : ℝ :=
  τ/(2*(((a+1+b : ℕ) : ℝ)+1))

theorem chosenInternalMass_pos (a b : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    0 < chosenInternalMass a b τ := by
  unfold chosenInternalMass
  positivity

theorem chosenInternalMass_bound (a b : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((a+1+b : ℕ) : ℝ)*chosenInternalMass a b τ < τ := by
  unfold chosenInternalMass
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity : 0 < 2*(((a+1+b : ℕ) : ℝ)+1))).mpr
  have hnon : 0 ≤ ((a+1+b : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- First fix the finite state counts a,b and output mass, then choose the
common internal-state mass to fit any requested positive residual budget. -/
theorem exists_internal_mass (a b : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ((a+1+b : ℕ) : ℝ)*ρ < τ :=
  ⟨chosenInternalMass a b τ,chosenInternalMass_pos a b hτ,chosenInternalMass_bound a b hτ⟩

#print axioms normalizers_mul
#print axioms output_mass_combined
#print axioms exists_internal_mass
end KM.QuantileActuatorMass
