import Mathlib

/-! Numerical parameter selection in TeX 769–787 and 926–947.
The two lemmas enforce s,η before ν. They do not choose a noise size N;
that still requires the analytic convergence theorem. -/
noncomputable section
namespace KM

theorem exists_regularization_parameters {κ₀ D ε ρ : ℝ}
    (hκ : 0 < κ₀) (hD : 0 ≤ D) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ s η : ℝ, 0 < s ∧ 0 < η ∧ s + 2*η < κ₀ ∧
      D*(s+2*η) < min (ε/4) (ρ/16) := by
  have hb : 0 < min (ε/4) (ρ/16) := lt_min (by linarith) (by linarith)
  obtain ⟨r, hr, hdr⟩ := exists_pos_mul_lt hb D
  let k := min r (κ₀/2)
  have hk : 0 < k := lt_min hr (by linarith)
  refine ⟨k/2, k/4, by positivity, by positivity, ?_, ?_⟩
  · have := min_le_right r (κ₀/2)
    dsimp [k] at *
    linarith
  · have hk' : k ≤ r := min_le_left _ _
    have := mul_le_mul_of_nonneg_left hk' hD
    nlinarith

theorem exists_noise_parameter {s K n L d ε ρ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ ν : ℝ, 0 < ν ∧
      K * (n*L*ν*Real.sqrt d/s) < min (ε/4) (ρ/16) := by
  have hb : 0 < min (ε/4) (ρ/16) := lt_min (by linarith) (by linarith)
  obtain ⟨ν, hν, hsmall⟩ := exists_pos_mul_lt hb (K*n*L*Real.sqrt d/s)
  refine ⟨ν, hν, ?_⟩
  convert hsmall using 1 <;> ring

/-- The n-player constants, with no replacement by the two-player constants. -/
def realizationK (n m : ℕ) : ℝ := 1 + (n : ℝ)*((m : ℝ)-1)
def realizationD (n : ℕ) (C : ℝ) : ℝ := 2*(n : ℝ)*C
def badTypeBound (n : ℕ) (L ν d s : ℝ) : ℝ := (n : ℝ)*L*ν*Real.sqrt d/s

theorem realizationK_ge_one {n m : ℕ} (hm : 1 ≤ m) : 1 ≤ realizationK n m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold realizationK
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hm')
  linarith

theorem realizationD_nonneg {n : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ realizationD n C := by unfold realizationD; positivity

theorem badTypeBound_nonneg {n : ℕ} {L ν d s : ℝ}
    (hL : 0 ≤ L) (hν : 0 ≤ ν) (hs : 0 < s) :
    0 ≤ badTypeBound n L ν d s := by unfold badTypeBound; positivity

#print axioms exists_regularization_parameters
#print axioms exists_noise_parameter
end KM
