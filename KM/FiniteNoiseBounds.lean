import Mathlib

/-!
# Scalar finite-noise comparison bounds

Source: `260908main5.tex`, lines 1681–1724.
The numerical iteration is proved here. Conditional expectations, PDE
consistency, and the derivation of the recurrences are explicit separate
obligations. All bounds apply to arbitrary numerical sequences, so no Markov
property or equilibrium uniqueness is assumed.
-/

namespace KM

theorem inverse_one_sub_le {z : ℝ} (hz : 0 ≤ z) (hsmall : z ≤ 1 / 2) :
    (1 - z)⁻¹ ≤ 1 + 2 * z := by
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (by linarith : 0 < 1 - z)).mpr
  have hproduct := mul_nonneg hz (show 0 ≤ 1 - 2 * z by linarith)
  nlinarith

/-- Finite Gronwall for a recurrence with the one-step forcing inside q.
The proof divides by neither q−1 nor a Lipschitz constant. -/
theorem finite_gronwall_forward {N : ℕ} {a : ℕ → ℝ} {q b : ℝ}
    (hq : 1 ≤ q) (hb : 0 ≤ b) (hzero : a 0 ≤ 0)
    (hstep : ∀ k < N, a (k + 1) ≤ q * (a k + b)) :
    ∀ k ≤ N, a k ≤ (k : ℝ) * q ^ k * b := by
  intro k
  induction k with
  | zero => simpa using hzero
  | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      have hi := ih (by omega : k ≤ N)
      have hpow : 1 ≤ q ^ k := one_le_pow₀ hq
      have hbpow : b ≤ q ^ k * b := by nlinarith
      calc
        a (k + 1) ≤ q * (a k + b) := hstep k hkN
        _ ≤ q * ((k : ℝ) * q ^ k * b + b) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ q * ((k : ℝ) * q ^ k * b + q ^ k * b) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) * b := by
          rw [Nat.cast_add_one, pow_succ]
          ring

/-- The same iteration run backwards from the terminal error. -/
theorem finite_gronwall_backward {N : ℕ} {a : ℕ → ℝ} {q b : ℝ}
    (hq : 1 ≤ q) (hb : 0 ≤ b) (hterminal : a N ≤ 0)
    (hstep : ∀ k < N, a k ≤ q * (a (k + 1) + b)) :
    ∀ k ≤ N, a k ≤ ((N - k : ℕ) : ℝ) * q ^ (N - k) * b := by
  have hreverse : ∀ j ≤ N, a (N - j) ≤ (j : ℝ) * q ^ j * b := by
    apply finite_gronwall_forward hq hb
    · simpa using hterminal
    · intro j hj
      have hk : N - (j + 1) < N := by omega
      have heq : N - (j + 1) + 1 = N - j := by omega
      simpa only [heq] using hstep (N - (j + 1)) hk
  intro k hk
  have h := hreverse (N - k) (Nat.sub_le N k)
  simpa only [Nat.sub_sub_self hk] using h

theorem finite_gronwall_backward_uniform {N : ℕ} {a : ℕ → ℝ} {q b : ℝ}
    (hq : 1 ≤ q) (hb : 0 ≤ b) (hterminal : a N ≤ 0)
    (hstep : ∀ k < N, a k ≤ q * (a (k + 1) + b)) :
    ∀ k ≤ N, a k ≤ (N : ℝ) * q ^ N * b := by
  intro k hk
  apply (finite_gronwall_backward hq hb hterminal hstep k hk).trans
  apply mul_le_mul_of_nonneg_right _ hb
  exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le N k))
    (pow_le_pow_right₀ hq (Nat.sub_le N k)) (by positivity) (by positivity)

/-- Euler growth over Nh=1 is bounded by the exponential, including C=0. -/
theorem euler_factor_pow_le_exp {N : ℕ} {h C : ℝ}
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hgrid : (N : ℝ) * h = 1) :
    (1 + h * C) ^ N ≤ Real.exp C := by
  have hbase : 1 + h * C ≤ Real.exp (h * C) := by
    simpa only [add_comm] using Real.add_one_le_exp (h * C)
  calc
    (1 + h * C) ^ N ≤ (Real.exp (h * C)) ^ N :=
      pow_le_pow_left₀ (by positivity) hbase N
    _ = Real.exp ((N : ℝ) * (h * C)) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp C := by congr 1; nlinarith [hgrid]

theorem backward_factor_pow_le_exp {N : ℕ} {h C : ℝ}
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hgrid : (N : ℝ) * h = 1) :
    (1 + 2 * h * C) ^ N ≤ Real.exp (2 * C) := by
  simpa only [mul_assoc, mul_left_comm h 2] using
    euler_factor_pow_le_exp hh (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hgrid

/-- A local h^(1+γ) forcing accumulates to h^γ over N steps with Nh=1. -/
theorem accumulated_local_error {N : ℕ} {h : ℝ} (hh : 0 < h)
    (hgrid : (N : ℝ) * h = 1) (L ρ C γ : ℝ) :
    (N : ℝ) * (h * L * ρ + C * h ^ (1 + γ)) = L * ρ + C * h ^ γ := by
  rw [Real.rpow_add hh, Real.rpow_one]
  calc
    (N : ℝ) * (h * L * ρ + C * (h * h ^ γ)) =
        ((N : ℝ) * h) * (L * ρ + C * h ^ γ) := by ring
    _ = L * ρ + C * h ^ γ := by rw [hgrid, one_mul]

/-- The backward estimate of lines 1697–1706, conditional on the scalar
recurrence obtained there by conditional expectation and consistency. -/
theorem backward_noise_bound {N : ℕ} {a : ℕ → ℝ} {h C₀ L ρ C γ : ℝ}
    (hh : 0 < h) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hgrid : (N : ℝ) * h = 1) (hsmall : h * C₀ ≤ 1 / 2)
    (hnonneg : ∀ k ≤ N, 0 ≤ a k) (hterminal : a N = 0)
    (hstep : ∀ k < N, (1 - h * C₀) * a k ≤
      a (k + 1) + h * L * ρ + C * h ^ (1 + γ)) :
    ∀ k ≤ N, a k ≤ Real.exp (2 * C₀) * (L * ρ + C * h ^ γ) := by
  let b := h * L * ρ + C * h ^ (1 + γ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hq : 1 ≤ 1 + 2 * h * C₀ := by nlinarith [mul_nonneg hh.le hC₀]
  have hden : 0 < 1 - h * C₀ := by linarith
  have hinv : (1 - h * C₀)⁻¹ ≤ 1 + 2 * h * C₀ := by
    simpa only [mul_assoc] using inverse_one_sub_le (mul_nonneg hh.le hC₀) hsmall
  have hnew (k : ℕ) (hk : k < N) :
      a k ≤ (1 + 2 * h * C₀) * (a (k + 1) + b) := by
    have hab : 0 ≤ a (k + 1) + b := add_nonneg (hnonneg _ (by omega)) hb
    calc
      a k ≤ (a (k + 1) + b) / (1 - h * C₀) := by
        apply (le_div_iff₀ hden).mpr
        dsimp [b]
        nlinarith [hstep k hk]
      _ = (1 - h * C₀)⁻¹ * (a (k + 1) + b) := by ring
      _ ≤ (1 + 2 * h * C₀) * (a (k + 1) + b) :=
        mul_le_mul_of_nonneg_right hinv hab
  intro k hk
  have hbound := finite_gronwall_backward_uniform hq hb hterminal.le hnew k hk
  have hexp := backward_factor_pow_le_exp hh.le hC₀ hgrid
  calc
    a k ≤ (N : ℝ) * (1 + 2 * h * C₀) ^ N * b := hbound
    _ ≤ (N : ℝ) * Real.exp (2 * C₀) * b := by gcongr
    _ = Real.exp (2 * C₀) * (L * ρ + C * h ^ γ) := by
      calc
        (N : ℝ) * Real.exp (2 * C₀) * b = Real.exp (2 * C₀) * ((N : ℝ) * b) := by ring
        _ = _ := by rw [accumulated_local_error hh hgrid L ρ C γ]

/-- A forward recurrence is controlled with the same constants on every
numerical path. The source application sets δ=C(ρ+h^(β/2)). -/
theorem forward_noise_bound {N : ℕ} {a : ℕ → ℝ} {h C₀ δ : ℝ}
    (hh : 0 ≤ h) (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δ)
    (hgrid : (N : ℝ) * h = 1) (hzero : a 0 = 0)
    (hstep : ∀ k < N, a (k + 1) ≤ (1 + h * C₀) * a k + h * δ) :
    ∀ k ≤ N, a k ≤ Real.exp C₀ * δ := by
  have hq : 1 ≤ 1 + h * C₀ := by linarith [mul_nonneg hh hC₀]
  have hb : 0 ≤ h * δ := mul_nonneg hh hδ
  have hnew (k : ℕ) (hk : k < N) :
      a (k + 1) ≤ (1 + h * C₀) * (a k + h * δ) := by
    have hprod := mul_nonneg (mul_nonneg hh hC₀) hb
    nlinarith [hstep k hk]
  intro k hk
  have hbound := finite_gronwall_forward hq hb hzero.le hnew k hk
  have hexp := euler_factor_pow_le_exp hh hC₀ hgrid
  calc
    a k ≤ (k : ℝ) * (1 + h * C₀) ^ k * (h * δ) := hbound
    _ ≤ (N : ℝ) * (1 + h * C₀) ^ N * (h * δ) := by
      apply mul_le_mul_of_nonneg_right _ hb
      exact mul_le_mul (Nat.cast_le.mpr hk) (pow_le_pow_right₀ hq hk)
        (by positivity) (by positivity)
    _ ≤ (N : ℝ) * Real.exp C₀ * (h * δ) := by gcongr
    _ = Real.exp C₀ * δ := by
      calc
        (N : ℝ) * Real.exp C₀ * (h * δ) = ((N : ℝ) * h) * (Real.exp C₀ * δ) := by ring
        _ = _ := by rw [hgrid, one_mul]

theorem control_error_from_state_error {state control C₀ δ : ℝ}
    (hC₀ : 0 ≤ C₀) (hstate : state ≤ Real.exp C₀ * δ)
    (hcontrol : control ≤ δ + C₀ * state) :
    control ≤ (1 + C₀ * Real.exp C₀) * δ := by
  have := mul_le_mul_of_nonneg_left hstate hC₀
  nlinarith

/-- Simultaneous state and control bounds over an arbitrary set of paths or
histories. No structure, probability law, adaptedness, or Markov assumption
is imposed on the index type Ω. The recurrences must hold on each index. -/
theorem forward_noise_bound_all_histories {Ω : Type*} {N : ℕ}
    (state control : Ω → ℕ → ℝ) {h C₀ δ : ℝ}
    (hh : 0 ≤ h) (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δ) (hgrid : (N : ℝ) * h = 1)
    (hzero : ∀ ω, state ω 0 = 0)
    (hstep : ∀ ω k, k < N →
      state ω (k + 1) ≤ (1 + h * C₀) * state ω k + h * δ)
    (hcontrol : ∀ ω k, k ≤ N → control ω k ≤ δ + C₀ * state ω k) :
    ∀ ω k, k ≤ N → state ω k ≤ Real.exp C₀ * δ ∧
      control ω k ≤ (1 + C₀ * Real.exp C₀) * δ := by
  intro ω k hk
  have hstate := forward_noise_bound hh hC₀ hδ hgrid (hzero ω) (hstep ω) k hk
  exact ⟨hstate, control_error_from_state_error hC₀ hstate (hcontrol ω k hk)⟩

/-- The zero-Lipschitz case needs no geometric-series denominator: the same
proved backward estimate specializes to direct accumulation. -/
theorem backward_noise_bound_zero_lipschitz {N : ℕ} {a : ℕ → ℝ} {h L ρ C γ : ℝ}
    (hh : 0 < h) (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hgrid : (N : ℝ) * h = 1)
    (hnonneg : ∀ k ≤ N, 0 ≤ a k) (hterminal : a N = 0)
    (hstep : ∀ k < N, a k ≤ a (k + 1) + h * L * ρ + C * h ^ (1 + γ)) :
    ∀ k ≤ N, a k ≤ L * ρ + C * h ^ γ := by
  have h := backward_noise_bound (C₀ := 0) hh le_rfl hL hρ hC hgrid
    (by norm_num) hnonneg hterminal (by simpa using hstep)
  simpa using h

end KM
