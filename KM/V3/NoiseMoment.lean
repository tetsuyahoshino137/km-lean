import KM.V3.GeometryTargets

noncomputable section
namespace KM.V3.Geometry
open scoped BigOperators
open Classical

private def noiseValue {J : ℕ} (x : Fin J) : ℝ := 2 * signal x - 1

private theorem noiseValue_rev {J : ℕ} (x : Fin J) : noiseValue x.rev = - noiseValue x := by
  have hJ : 0 < J := Nat.zero_lt_of_lt x.isLt
  have hx : x.val < J := x.isLt
  have he : x.rev.val + x.val + 1 = J := by simp [Fin.rev]; omega
  have hre : (x.rev.val : ℝ) + x.val + 1 = J := by exact_mod_cast he
  have hJr : (J : ℝ) ≠ 0 := by positivity
  unfold noiseValue signal
  field_simp
  linarith

private theorem noiseValue_bound {J : ℕ} (x : Fin J) : |noiseValue x| ≤ 1 := by
  have hJ : 0 < J := Nat.zero_lt_of_lt x.isLt
  have hpos : (0 : ℝ) < J := by positivity
  have hx : (x.val : ℝ) + 1 ≤ J := by exact_mod_cast x.isLt
  rw [noiseValue,signal,abs_le]
  constructor <;> field_simp <;> linarith [show (0 : ℝ) ≤ x.val by positivity]

private def flip {D : Type} {N J : ℕ} (k : Fin N) :
    (Fin N → D → Fin J) ≃ (Fin N → D → Fin J) where
  toFun x l c := if l = k then (x l c).rev else x l c
  invFun x l c := if l = k then (x l c).rev else x l c
  left_inv x := by funext l c; by_cases h : l = k <;> simp [h]
  right_inv x := by funext l c; by_cases h : l = k <;> simp [h]

/-- Uniform second moment for one coordinate, before dividing by the number
of full histories. Sign reversal at one time annihilates each cross term. -/
theorem W_secondMoment {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    {N J : ℕ} (hN : 0 < N) (c : Coord A) :
    ∑ x : Fin N → Coord A → Fin J, (W x c) ^ 2 ≤ Fintype.card (Fin N → Coord A → Fin J) := by
  let H := Fin N → Coord A → Fin J
  let z (x : H) (k : Fin N) := noiseValue (x k c)
  have hdiag (k : Fin N) : ∑ x : H, z x k * z x k ≤ Fintype.card H := calc
    _ ≤ ∑ _x : H, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      have ha := abs_le.mp (noiseValue_bound (x k c))
      dsimp [z]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 1 + noiseValue (x k c) by linarith [ha.1])]
    _ = _ := by simp
  have hinner (k : Fin N) : (∑ l : Fin N, ∑ x : H, z x k * z x l) ≤ Fintype.card H := by
    rw [Finset.sum_eq_single k]
    · exact hdiag k
    · intro l _ hl
      let F (x : H) := z x k * z x l
      have hflip (x : H) : F (flip k x) = -F x := by simp [F,z,flip,hl,noiseValue_rev]
      have hs := (flip (D := Coord A) (J := J) k).sum_comp F
      simp only [hflip, Finset.sum_neg_distrib] at hs
      change ∑ x, F x = 0
      linarith
    · simp
  have hsum : (∑ x : H, (∑ k, z x k)^2) ≤ (N : ℝ) * Fintype.card H := calc
    _ = ∑ k : Fin N, ∑ l : Fin N, ∑ x : H, z x k * z x l := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp_rw [mul_comm (z _ _) (z _ k)]
    _ ≤ ∑ _k : Fin N, (Fintype.card H : ℝ) := Finset.sum_le_sum fun k _ => hinner k
    _ = _ := by simp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  change (∑ x : H, ((∑ k, z x k) / Real.sqrt N) ^ 2) ≤ _
  simp only [div_pow, Real.sq_sqrt hNr.le, ← Finset.sum_div]
  rw [div_le_iff₀ hNr, mul_comm]
  exact hsum

end KM.V3.Geometry
