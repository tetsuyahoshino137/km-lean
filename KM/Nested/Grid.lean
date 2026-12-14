import KM.Nested.MomentTargets

/-! Reflection of the midpoint grid about its center, including singleton grids. -/
noncomputable section
namespace KM.Nested

theorem gridMeanStatement_proved : GridMeanStatement := by
  intro n J hJ b
  have hpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have pair (j : Fin J) : grid n b j + grid n b (Fin.revPerm j) = 2*b := by
    have hj : j.val + j.rev.val + 1 = J := by simp [Fin.rev]; omega
    have hr : (j.val : ℝ) + j.rev.val + 1 = J := by exact_mod_cast hj
    change grid n b j + grid n b j.rev = _
    unfold grid step
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * (n : ℝ)) hr]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => pair j)
  rw [Finset.sum_add_distrib, Equiv.sum_comp Fin.revPerm (grid n b), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  unfold avg
  rw [Fintype.card_fin, div_eq_iff hpos.ne']
  linarith

theorem gridVarianceStatement_proved : GridVarianceStatement := by
  intro n J hJ b
  have hpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hbound (j : Fin J) : (grid n b j - b)^2 ≤ 4 * (n : ℝ)^2 := by
    have hj : (j.val : ℝ) + 1 ≤ J := by exact_mod_cast j.isLt
    have hu : grid n b j - b ≤ 2*(n:ℝ) := by
      unfold grid step
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) n)]
    have hl : -(2*(n:ℝ)) ≤ grid n b j - b := by
      unfold grid step
      linarith [show 0 ≤ ((j.val:ℝ)+1/2) * (4 * n / J) by positivity]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  unfold avg
  rw [Fintype.card_fin, div_le_iff₀ hpos]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm (J:ℝ)] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbound j)

end KM.Nested
