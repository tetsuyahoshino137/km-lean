import KM.V3.Averaging
import KM.V3.ComparisonForward
import KM.V3.ComparisonTree

noncomputable section
open scoped BigOperators

namespace KM.V3.Comparison

variable {D U : Type} [Fintype D] [Fintype U]

private theorem grid_norm_le {J : ℕ} (hJ : 0 < J) (v : Noise D J) :
    ‖gridPoint v‖ ≤ Real.sqrt (Fintype.card D) := by
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hc (c : D) : |gridPoint v c| ≤ 1 := by
    change |(-1 : ℝ) + (2 * ((v c).val : ℝ) + 1) / J| ≤ 1
    have hv : ((v c).val : ℝ) + 1 ≤ J := by exact_mod_cast (v c).isLt
    have hlow : (0 : ℝ) ≤ (2 * ((v c).val : ℝ) + 1) / J := by positivity
    have hhigh : (2 * ((v c).val : ℝ) + 1) / J ≤ 2 :=
      (div_le_iff₀ hj).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa using norm_le_of_coordinates (gridPoint v) zero_le_one hc

/-- A single ball contains all partial sums, uniformly over grids, rules and histories. -/
private theorem paths_bounded (s : Data D U) :
    ∃ R : ℝ, ∀ (J : ℕ), 0 < J → ∀ (p : Rules s.P s.N J) (k : ℕ) (hk : k ≤ s.N)
      (ξ : History D J k), partialSum s.ν p hk ξ ∈ Metric.closedBall 0 R := by
  obtain ⟨r, hr⟩ := s.bounded_P.subset_closedBall 0
  let q := s.ν / Real.sqrt s.N
  let B := (s.N : ℝ)⁻¹ * max r 0 + q * Real.sqrt (Fintype.card D)
  have hq : 0 ≤ q := div_nonneg s.ν_pos.le (Real.sqrt_nonneg _)
  have hi : 0 ≤ (s.N : ℝ)⁻¹ := by positivity
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hi (le_max_right ..))
    (mul_nonneg hq (Real.sqrt_nonneg _))
  refine ⟨s.N * B, ?_⟩
  intro J hJ p k hk ξ
  have bound (n : ℕ) (hn : n ≤ s.N) (w : History D J n) : ‖partialSum s.ν p hn w‖ ≤ n * B := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih =>
      let past := «prefix» (Nat.le_succ n) w
      have H := ih (Nat.le_trans (Nat.le_succ n) hn) past
      have Hp : ‖(p ⟨n, hn⟩ past : Vec D)‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hr (p ⟨n, hn⟩ past).property
      rw [partialSum]
      refine (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _ |>.trans ?_)
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi, abs_of_nonneg (show 0 ≤ s.ν / Real.sqrt s.N from hq), Nat.cast_succ]
      change ‖partialSum s.ν p _ past‖ + (s.N : ℝ)⁻¹ * ‖(p ⟨n, hn⟩ past : Vec D)‖ +
        q * ‖gridPoint (w (Fin.last n))‖ ≤ ((n : ℝ) + 1) * B
      have Hr := mul_le_mul_of_nonneg_left (Hp.trans (le_max_left r 0)) hi
      have Hv := mul_le_mul_of_nonneg_left (grid_norm_le hJ (w (Fin.last n))) hq
      dsimp only [B] at H ⊢
      linarith
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (bound k hk ξ).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hB)

private theorem partialSum_snoc {P : Set (Vec D)} {N J k : ℕ}
    (ν : ℝ) (p : Rules P N J) (hk : k < N) (ξ : History D J k) (v : Noise D J) :
    partialSum ν p hk (Fin.snoc ξ v) =
      partialSum ν p hk.le ξ + (N : ℝ)⁻¹ • (p ⟨k, hk⟩ ξ : Vec D) +
      (ν / Real.sqrt N) • gridPoint v := by
  have hp : «prefix» (Nat.le_succ k) (Fin.snoc ξ v) = ξ := by
    funext j
    change (@Fin.snoc k (fun _ => Noise D J) ξ v) j.castSucc = ξ j
    exact Fin.snoc_castSucc _ _ _
  rw [partialSum, hp, Fin.snoc_last]

/-- Terminal step of the backwards induction in (C_k). -/
theorem terminalControl_of_terminalValue (s : Data D U)
    (ht : ∀ {J : ℕ} (p : Rules s.P s.N J) (ξ : History D J s.N),
      conditionalValue s.ν s.V p (le_refl _) ξ = s.V (partialSum s.ν p (le_refl _) ξ)) :
    Ck s s.N (le_refl _) := by
  obtain ⟨R, hball⟩ := paths_bounded s
  intro η hη
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Vec D) R).uniformContinuousOn_of_continuous s.continuous_V.continuousOn) η hη
  refine ⟨δ, hδ, 1, zero_lt_one, 1, ?_⟩
  intro J _ hJ p q _ _ ξ ζ hx
  rw [ht, ht]
  simpa only [dist_eq_norm] using H _ (hball J hJ p _ _ ξ) _ (hball J hJ q _ _ ζ)
    (by simpa only [dist_eq_norm] using hx)

/-- Step from (C_{k+1}) to (C_k). Apply the averaging estimate to two
conditional expectations and absorb the return term with coefficient γ. -/
theorem backwardStep (s : Data D U) (hγ : gamma s < 1) {k : ℕ} (hk : k < s.N)
    (hnorm : ∀ {J : ℕ}, 0 < J → ∀ (p : Rules s.P s.N J) (ξ : History D J (k+1)),
      ‖conditionalValue s.ν s.V p hk ξ‖ ≤ s.M)
    (htower : ∀ {J : ℕ}, 0 < J → ∀ (p : Rules s.P s.N J) (ξ : History D J k),
      conditionalValue s.ν s.V p hk.le ξ =
        gridMean (fun v => conditionalValue s.ν s.V p hk (Fin.snoc ξ v)))
    (ih : Ck s (k+1) hk) : Ck s k hk.le := by
  intro η hη
  let K := s.M * Real.sqrt (Fintype.card D) / (s.ν / Real.sqrt s.N)
  let α := (1 - gamma s) * η / 4
  have hn : 0 < (s.N : ℝ) := by exact_mod_cast s.N_pos
  have hsn : 0 < Real.sqrt (s.N : ℝ) := Real.sqrt_pos.mpr hn
  have hm : 0 ≤ s.M := (norm_nonneg _).trans (s.bound_V 0)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hm (Real.sqrt_nonneg _))
    (div_nonneg s.ν_pos.le hsn.le)
  have hα : 0 < α := div_pos (mul_pos (sub_pos.mpr hγ) hη) (by norm_num)
  obtain ⟨δ', hδ', e', he', J', H⟩ := ih α hα
  let δ := α / (K + 1)
  have hk1 : 0 < K + 1 := by linarith
  have hδ : 0 < δ := div_pos hα hk1
  have hKδ : K*δ ≤ α := by
    have He : (K + 1) * δ = α := by dsimp [δ]; field_simp
    nlinarith
  let e := min e' ((s.N : ℝ) * δ / 2)
  have he : 0 < e := lt_min he' (by positivity)
  have he'le : e ≤ e' := min_le_left .. 
  have heδ : 2 * e ≤ (s.N : ℝ) * δ := by
    linarith [show e ≤ (s.N : ℝ) * δ / 2 from min_le_right ..]
  obtain ⟨J₁, hcut⟩ := exists_nat_gt (2*s.ν*Real.sqrt (Fintype.card D) / (δ' * Real.sqrt s.N))
  refine ⟨δ, hδ, e, he, max J' J₁, ?_⟩
  intro J hmax hJ p q hp hq ξ ζ hx
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hJJ' : J' ≤ J := (le_max_left ..).trans hmax
  have hwidth : 2*s.ν*Real.sqrt (Fintype.card D) / ((J:ℝ) * Real.sqrt s.N) < δ' := by
    have HJ : (J₁ : ℝ) ≤ J := by exact_mod_cast (le_max_right J' J₁).trans hmax
    apply (div_lt_iff₀ (mul_pos hj hsn)).mpr
    have HH := (div_lt_iff₀ (mul_pos hδ' hsn)).mp (hcut.trans_le HJ)
    linarith
  let n := (s.N : ℝ)⁻¹
  let a : Vec D := p ⟨k,hk⟩ ξ
  let b : Vec D := q ⟨k,hk⟩ ζ
  let x := partialSum s.ν p hk.le ξ
  let z := partialSum s.ν q hk.le ζ
  let m := x + n • a
  let m' := z + n • b
  let F := fun v : Noise D J => conditionalValue s.ν s.V p hk (Fin.snoc ξ v)
  let F' := fun v : Noise D J => conditionalValue s.ν s.V q hk (Fin.snoc ζ v)
  let dY := ‖conditionalValue s.ν s.V p hk.le ξ - conditionalValue s.ν s.V q hk.le ζ‖
  have hab := responses_dist s hp hq ⟨k,hk⟩ ξ ζ
  change ‖a-b‖ ≤ 2*e + s.Lf*dY at hab
  have hmean := averagingStatement_proved (D := D) (U := U) s.N J s.N_pos hJ
    s.ν s.M α s.ν_pos hm hα.le m m' F F'
    (fun v => hnorm hJ p _) (fun v => hnorm hJ q _) (by
      intro v w hvw
      apply le_of_lt
      apply H J hJJ' hJ p q (response_mono hp he'le) (response_mono hq he'le)
        (Fin.snoc ξ v) (Fin.snoc ζ w)
      rw [partialSum_snoc, partialSum_snoc]
      exact hvw.trans_lt hwidth)
  have hdY : dY ≤ α + K*‖m-m'‖ := by
    dsimp only [dY]
    rw [htower hJ p ξ, htower hJ q ζ]
    exact hmean
  have hi : 0 ≤ n := inv_nonneg.mpr hn.le
  have hcenter : ‖m-m'‖ ≤ ‖x-z‖ + n * ‖a-b‖ := by
    dsimp only [m,m']
    rw [add_sub_add_comm, ← smul_sub]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi] using norm_add_le (x-z) (n • (a-b))
  have hcoef : K * n * s.Lf = gamma s := by
    dsimp [K, n, gamma]
    field_simp [s.ν_pos.ne', hsn.ne', hn.ne']
    rw [Real.sq_sqrt hn.le]
  have hscaled : n*(2*e) ≤ δ := by
    dsimp only [n]
    rw [← div_eq_inv_mul, div_le_iff₀ hn]
    linarith
  have hret : dY ≤ α + K*δ + K*δ + gamma s * dY := calc
    dY ≤ α + K*(‖x-z‖ + n*‖a-b‖) := hdY.trans (by gcongr)
    _ ≤ α + K*(δ + n*(2*e + s.Lf*dY)) := by gcongr
    _ = α + K*δ + K*(n*(2*e)) + gamma s * dY := by rw [← hcoef]; ring
    _ ≤ _ := by gcongr
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hγ)).mp
  change (1 - gamma s) * dY < (1 - gamma s) * η
  dsimp only [α] at hret
  dsimp only [α] at hKδ
  nlinarith [mul_pos (sub_pos.mpr hγ) hη]

/-- Step 2: start from uniform continuity on the common compact ball,
then iterate the one-step comparison from N down to zero. -/
theorem conditionalControlStatement_proved : ConditionalControlStatement (D := D) (U := U) := by
  intro s hγ k hk
  apply Nat.decreasingInduction (motive := fun j hj => Ck s j hj) _ _ hk
  · intro j hj ih
    exact backwardStep s hγ hj
      (fun hJ p ξ => conditionalValue_norm_le s hJ p hj ξ)
      (fun hJ p ξ => conditionalValue_tower hJ s.ν s.V p hj ξ) ih
  · exact terminalControl_of_terminalValue s (fun p ξ => conditionalValue_terminal s.ν s.V p ξ)

theorem sameHistoryStatement_proved : SameHistoryStatement (D := D) (U := U) :=
  sameHistory_of_conditionalControl conditionalControlStatement_proved

/-- Lemma A. Step 2 uses Step 1 at each backwards induction step, and
Step 3 uses Step 2 at each forward induction step. -/
theorem comparisonStatement_proved : ComparisonStatement (D := D) (U := U) :=
  comparison_of_sameHistory sameHistoryStatement_proved

end KM.V3.Comparison
