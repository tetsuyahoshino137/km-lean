import KM.V3.NoiseMoment

noncomputable section
namespace KM.V3.Geometry
open scoped BigOperators

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

theorem largeProbability_le (hA : ∀ i, 2 ≤ Fintype.card (A i)) (b : ℝ) (hb : 0 < b)
    (N J : ℕ) (hN : 0 < N) (hJ : 0 < J) :
    largeProbability (A := A) b (nu (A := A) b) N J ≤ b ^ 2 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hi =>
    letI := hi
    have hz : mStar (A := A) = 0 := by simp [mStar]
    simp [largeProbability, small, nu, hz, sq_nonneg]
  | inr hi =>
    let i := Classical.choice hi
    let j0 : Coord A := ⟨i,⟨0, by have := hA i; omega⟩⟩
    letI : Nonempty (Coord A) := ⟨j0⟩
    letI : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
    let H := Fin N → Coord A → Fin J
    let d : ℝ := Fintype.card (Coord A)
    let m : ℝ := mStar (A := A)
    have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    have hm : 0 < m := by
      have h := Finset.le_sup (s := (Finset.univ : Finset I)) (f := fun j => Fintype.card (A j)) (Finset.mem_univ i)
      change 0 < ((mStar (A := A)) : ℝ)
      exact Nat.cast_pos.mpr (lt_of_lt_of_le (by have := hA i; omega : 0 < Fintype.card (A i)) h)
    have hc : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
    have hsqr := Real.sqrt_pos.mpr hd
    have hcut (x : H) : small b (nu (A := A) b) x ↔ ‖W x‖ ≤ Real.sqrt d / b := by
      change b ^ 2 / (4 * m * Real.sqrt d) * ‖W x‖ ≤ b / (4*m) ↔ _
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), le_div_iff₀ hb]
      have hmul : 0 < 4 * m * b := by positivity
      convert mul_le_mul_iff_of_pos_right hmul using 1 <;> ring_nf
    have hcost (x : H) : (if small b (nu (A := A) b) x then (0 : ℝ) else 1) ≤
        b ^ 2 / d * ∑ c, W x c ^ 2 := by
      split_ifs with hx
      · positivity
      · rw [hcut, pi_norm_le_iff_of_nonneg (by positivity)] at hx
        push_neg at hx
        obtain ⟨c, hlarge⟩ := hx
        have hx' := (div_lt_iff₀ hb).mp hlarge
        have hs := (sq_lt_sq₀ hsqr.le (by positivity : 0 ≤ ‖W x c‖ * b)).mpr hx'
        rw [Real.sq_sqrt hd.le, mul_pow, Real.norm_eq_abs, sq_abs] at hs
        have h1 : 1 ≤ b ^ 2 / d * (W x c ^ 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hd]
          linarith only [hs]
        exact h1.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => sq_nonneg (W x j)) (Finset.mem_univ c)) (by positivity))
    have henergy : ∑ x : H, ∑ c, (W x c)^2 ≤ d * Fintype.card H := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _c : Coord A, (Fintype.card H : ℝ) := Finset.sum_le_sum fun c _ => W_secondMoment hN c
        _ = _ := by simp [d]
    change (∑ x : H, if small b (nu (A := A) b) x then 0 else 1) / Fintype.card H ≤ b ^ 2
    rw [div_le_iff₀ hc]
    calc
      _ ≤ ∑ x : H, (b ^ 2 / d) * ∑ c, (W x c) ^ 2 := Finset.sum_le_sum fun x _ => hcost x
      _ = (b ^ 2 / d) * ∑ x : H, ∑ c, (W x c) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (b ^ 2 / d) * (d * Fintype.card H) := mul_le_mul_of_nonneg_left henergy (by positivity)
      _ = _ := by field_simp

end KM.V3.Geometry
