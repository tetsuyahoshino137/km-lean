import KM.V3.GeometryTargets

noncomputable section
namespace KM.V3.Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

theorem chooseConstantsStatement_proved : ChooseConstantsStatement (I := I) := by
  intro ε ρ hε hρ
  let c : ℝ := 3 * (Fintype.card I : ℝ) + 4
  have hc : 0 < c := by dsimp [c]; positivity
  let t := min ε (ρ / 2)
  have ht : 0 < t := lt_min hε (by positivity)
  refine ⟨min (1/4) (t / (2*c)), lt_min (by norm_num) (by positivity), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · change c * min (1/4) (t / (2*c)) < t
    calc
      _ ≤ c * (t / (2*c)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ = t / 2 := by field_simp
      _ < t := by linarith

theorem chooseNStatement_proved : ChooseNStatement (A := A) := by
  intro L M ν hν
  let x := L * M * Real.sqrt (Fintype.card (Coord A))
  obtain ⟨k, hk⟩ := exists_nat_gt (x / ν)
  let n := k + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (k : ℝ) < n := by change _ < ((k + 1 : ℕ) : ℝ); push_cast; linarith
  refine ⟨n ^ 2, pow_pos hn _, ?_⟩
  change x / (ν * Real.sqrt ((n ^ 2 : ℕ) : ℝ)) < 1
  rw [Nat.cast_pow, Real.sqrt_sq hn'.le, div_lt_one (mul_pos hν hn')]
  simpa only [mul_comm] using (div_lt_iff₀ hν).mp (hk.trans hkn)

end KM.V3.Geometry
