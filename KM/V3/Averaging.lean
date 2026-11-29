import KM.V3.ComparisonTargets

noncomputable section
open scoped BigOperators
open Finset

namespace KM.V3.Comparison

/-- Translate by the integer part of the displacement in grid units.
An index that wraps around is charged one grid interval. -/
private theorem shiftNonneg {J : ℕ} (hJ : 0 < J) {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    ∃ (r : Equiv.Perm (Fin J)) (b : Finset (Fin J)),
      (b.card : ℝ) * h ≤ t ∧
      ∀ x ∉ b, |t + h * (x.val : ℝ) - h * ((r x).val : ℝ)| ≤ h := by
  classical
  by_cases hfar : (J : ℝ) * h ≤ t
  · exact ⟨Equiv.refl _, univ, by simpa using hfar, by simp⟩
  let s := ⌊t / h⌋₊
  have hslo : (s : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))
  have hshi : t < ((s : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
  have hs : s < J := by
    by_contra! H
    exact hfar ((mul_le_mul_of_nonneg_right (by exact_mod_cast H) hh.le).trans hslo)
  let y : Fin J := ⟨s, hs⟩
  let boundary : Fin J := ⟨J - 1 - s, by omega⟩
  letI : NeZero J := ⟨Nat.ne_of_gt hJ⟩
  refine ⟨Equiv.addRight y, Ioi boundary, ?_, ?_⟩
  · have hc : (Ioi boundary).card = s := by
      rw [Fin.card_Ioi]
      dsimp [boundary]
      omega
    simpa [hc] using hslo
  · intro x hx
    have hxb : x ≤ boundary := by simpa using hx
    have hxval : x.val ≤ J - 1 - s := hxb
    have hxs : x.val + s < J := by omega
    have hxval' : ((Equiv.addRight y) x).val = x.val + s := by
      change ((x + y).val) = x.val + s
      rw [Fin.val_add, Nat.mod_eq_of_lt hxs]
    rw [hxval', Nat.cast_add]
    apply abs_le.mpr
    constructor <;> nlinarith

private theorem shiftCoordinate {J : ℕ} (hJ : 0 < J) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∃ (r : Equiv.Perm (Fin J)) (b : Finset (Fin J)),
      (b.card : ℝ) * h ≤ |t| ∧
      ∀ x ∉ b, |t + h * (x.val : ℝ) - h * ((r x).val : ℝ)| ≤ h := by
  classical
  by_cases ht : 0 ≤ t
  · simpa [abs_of_nonneg ht] using shiftNonneg hJ hh ht
  obtain ⟨r, b, hsize, hnear⟩ := shiftNonneg hJ hh (t := -t) (by linarith)
  refine ⟨r.symm, b.map r.toEmbedding, ?_, ?_⟩
  · simpa [abs_of_neg (lt_of_not_ge ht)] using hsize
  · intro x hx
    have hpre : r.symm x ∉ b := by
      intro h
      exact hx (mem_map.mpr ⟨r.symm x, h, r.apply_symm_apply x⟩)
    have h := hnear (r.symm x) hpre
    rw [r.apply_symm_apply] at h
    convert h using 1
    rw [← abs_neg]
    congr 1
    ring

private theorem coordinateFrequency {D : Type} [Fintype D] [DecidableEq D] {J : ℕ} (hJ : 0 < J)
    (c : D) (b : Finset (Fin J)) :
    ((J : ℝ) ^ Fintype.card D)⁻¹ *
      (∑ v : Noise D J, if v c ∈ b then (1 : ℝ) else 0) = (b.card : ℝ) / J := by
  classical
  let S := univ.filter (fun v : Noise D J => v c ∈ b)
  have hcard : S.card = b.card * J ^ (Fintype.card D - 1) := calc
    S.card = ∑ x ∈ b, (S.filter (fun v => v c = x)).card := by
      apply card_eq_sum_card_fiberwise
      intro v hv
      exact (mem_filter.mp hv).2
    _ = ∑ _x ∈ b, J ^ (Fintype.card D - 1) := by
      apply sum_congr rfl
      intro x hx
      have heq : S.filter (fun v => v c = x) =
          univ.filter (fun v : Noise D J => v c = x) := by
        ext v
        simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun hv => ⟨hv ▸ hx, hv⟩⟩
      rw [heq]
      simpa only [Fintype.piFinset_univ, card_univ, Fintype.card_fin] using
        Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin J)) c (mem_univ x)
    _ = _ := by simp
  have hd : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨c⟩
  have hpow : (J : ℝ) ^ Fintype.card D = (J : ℝ) ^ (Fintype.card D - 1) * J := by
    simpa only [← pow_succ] using congrArg (fun n => (J : ℝ)^n)
      (show Fintype.card D = (Fintype.card D - 1) + 1 by omega)
  have hreal : (∑ v : Noise D J, if v c ∈ b then (1 : ℝ) else 0) = S.card := by
    simp [S, sum_boole]
  rw [hreal, hcard, Nat.cast_mul, Nat.cast_pow, hpow]
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  field_simp

theorem norm_le_of_coordinates {D : Type} [Fintype D] (x : Vec D)
    {h : ℝ} (hh : 0 ≤ h) (hx : ∀ c, |x c| ≤ h) :
    ‖x‖ ≤ h * Real.sqrt (Fintype.card D) := by
  have hsum : ‖x‖ ^ 2 ≤ (Fintype.card D : ℝ) * h^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ c, ‖x c‖ ^ 2 ≤ ∑ _c : D, h ^ 2 :=
        sum_le_sum (fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hx c) 2)
      _ = _ := by simp
  have hs := Real.sq_sqrt (show 0 ≤ (Fintype.card D : ℝ) by positivity)
  have hr := Real.sqrt_nonneg (Fintype.card D)
  nlinarith [mul_nonneg hh hr, sq_nonneg (‖x‖ - h * Real.sqrt (Fintype.card D)),
    mul_self_nonneg (h * Real.sqrt (Fintype.card D)),
    show (h * Real.sqrt (Fintype.card D)) ^ 2 = (Fintype.card D : ℝ) * h^2 by
      rw [mul_pow, hs]; ring]

theorem sum_abs_le {D : Type} [Fintype D] (x : Vec D) :
    ∑ c, |x c| ≤ Real.sqrt (Fintype.card D) * ‖x‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset D) (fun _ => (1:ℝ)) (fun c => |x c|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have hn : ‖x‖ ^ 2 = ∑ c, |x c| ^ 2 := PiLp.norm_sq_eq_of_L2 _ x
  have hs := Real.sq_sqrt (show 0 ≤ (Fintype.card D : ℝ) by positivity)
  have hr : 0 ≤ Real.sqrt (Fintype.card D) * ‖x‖ := by positivity
  have he : (Real.sqrt (Fintype.card D) * ‖x‖)^2 = (Fintype.card D : ℝ) * ∑ c, |x c|^2 := by
    rw [mul_pow, hs, hn]
  nlinarith [sq_nonneg ((∑ c, |x c|) - Real.sqrt (Fintype.card D) * ‖x‖)]

/-- Length of the intersection of the two coordinate intervals of the cubes. -/
def intervalOverlap (q m m' : ℝ) : ℝ :=
  max 0 (min (m + q) (m' + q) - max (m - q) (m' - q))

private theorem uncovered_length (q m m' : ℝ) :
    2*q - intervalOverlap q m m' = min (2*q) |m-m'| := by
  rcases le_total m m' with h|h
  · rw [intervalOverlap, min_eq_left (show m+q ≤ m'+q by linarith),
      max_eq_right (show m-q ≤ m'-q by linarith),
      abs_of_nonpos (sub_nonpos.mpr h)]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  · rw [intervalOverlap, min_eq_right (show m'+q ≤ m+q by linarith),
      max_eq_left (show m'-q ≤ m-q by linarith),
      abs_of_nonneg (sub_nonneg.mpr h)]
    simp only [max_def, min_def]
    split_ifs <;> linarith

/-- Count the widths of all wrapped grid cells in one coordinate. This
total width is bounded by the length of the interval outside the overlap. -/
private theorem wrapped_length_le {J : ℕ} (hJ : 0 < J) {q m m' : ℝ} (hq : 0 < q)
    (b : Finset (Fin J)) (hsize : (b.card : ℝ) * (2*q/J) ≤ |m-m'|) :
    (b.card : ℝ) * (2*q/J) ≤ 2*q - intervalOverlap q m m' := by
  rw [uncovered_length]
  refine le_min ?_ hsize
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hb : b.card ≤ J := by simpa using b.card_le_univ
  calc
    _ ≤ (J : ℝ) * (2*q/J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
    _ = _ := by field_simp

/-- Eq:averaging. Match grid points by coordinatewise cyclic translations.
Only coordinates that wrap around contribute to the unmatched fraction. -/
theorem averagingStatement_proved {D U : Type} [Fintype D] [Fintype U] :
    AveragingStatement (D := D) (U := U) := by
  classical
  intro N J hN hJ ν M η hν hM hη m m' ψ ψ' hψ hψ' close
  let q := ν / Real.sqrt N
  let h := 2 * q / J
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq : 0 < q := div_pos hν (Real.sqrt_pos.mpr hn)
  have hh : 0 < h := div_pos (by positivity) hj
  let δ := m - m'
  choose r b hsize hnear using fun c : D => shiftCoordinate hJ hh (δ c)
  let R : Equiv.Perm (Noise D J) := Equiv.piCongrRight r
  let penalty := fun (v : Noise D J) (c : D) => 2 * M * (if v c ∈ b c then 1 else 0 : ℝ)
  have hpen : ∀ v c, 0 ≤ penalty v c := by
    intro v c
    dsimp [penalty]
    split_ifs <;> positivity
  have hbound (v : Noise D J) :
      ‖ψ v - ψ' (R v)‖ ≤ η + ∑ c, penalty v c := by
    by_cases good : ∀ c : D, v c ∉ b c
    · have hcoord (c : D) :
          |((m + q • gridPoint v) - (m' + q • gridPoint (R v))) c| ≤ h := by
        have H := hnear c (v c) (good c)
        change |(m c + q * (-1 + (2 * ((v c).val : ℝ) + 1) / J)) -
          (m' c + q * (-1 + (2 * (((r c) (v c)).val : ℝ) + 1) / J))| ≤ h
        convert H using 1
        congr 1
        change _ = (m c - m' c) + (2*q/J) * _ - (2*q/J) * _
        ring
      have H := norm_le_of_coordinates _ hh.le hcoord
      have hnear' : ‖(m + q • gridPoint v) - (m' + q • gridPoint (R v))‖ ≤
          2 * ν * Real.sqrt (Fintype.card D) / ((J : ℝ) * Real.sqrt N) := by
        convert H using 1
        dsimp [h,q]
        ring
      exact (close v (R v) hnear').trans (le_add_of_nonneg_right (sum_nonneg fun c _ => hpen v c))
    · push_neg at good
      obtain ⟨c, hc⟩ := good
      have H := single_le_sum (fun j (_ : j ∈ (univ : Finset D)) => hpen v j) (mem_univ c)
      have H' : 2*M ≤ ∑ j, penalty v j := by simpa [penalty, hc] using H
      have htriangle := (norm_sub_le (ψ v) (ψ' (R v))).trans (add_le_add (hψ v) (hψ' (R v)))
      linarith
  let a := ((J : ℝ) ^ Fintype.card D)⁻¹
  have ha : 0 ≤ a := by positivity
  have hconst : a * (∑ _v : Noise D J, η) = η := by
    simp [a, Noise, hj.ne']
  have hsum : a * ∑ v : Noise D J, (η + ∑ c, penalty v c) =
      η + ∑ c, 2*M*((b c).card / (J : ℝ)) := by
    rw [sum_add_distrib, mul_add, hconst, sum_comm, mul_sum]
    congr 1
    apply sum_congr rfl
    intro c _
    unfold penalty
    rw [← mul_sum]
    calc
      _ = 2 * M * (a * ∑ v : Noise D J, (if v c ∈ b c then 1 else 0 : ℝ)) := by ring
      _ = _ := by rw [show a * ∑ v : Noise D J, (if v c ∈ b c then 1 else 0 : ℝ) =
        (b c).card / (J : ℝ) from coordinateFrequency hJ c (b c)]
  let outside := fun c : D => 2*q - intervalOverlap q (m c) (m' c)
  have hpenalty (c : D) : 2 * M * ((b c).card / (J : ℝ)) ≤ (M / q) * outside c := by
    have H := wrapped_length_le hJ hq (b c) (m := m c) (m' := m' c) (hsize c)
    have eq : 2*M*((b c).card / (J : ℝ)) =
        (M/q)*((b c).card * (2*q/J)) := by field_simp
    rw [eq]
    exact mul_le_mul_of_nonneg_left H (div_nonneg hM hq.le)
  calc
    ‖gridMean ψ - gridMean ψ'‖ =
        ‖a • ∑ v : Noise D J, (ψ v - ψ' (R v))‖ := by
      rw [sum_sub_distrib, Equiv.sum_comp R ψ', smul_sub]
      rfl
    _ ≤ a * ∑ v : Noise D J, ‖ψ v - ψ' (R v)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha
    _ ≤ a * ∑ v : Noise D J, (η + ∑ c, penalty v c) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => hbound v) ha
    _ = η + ∑ c, 2*M*((b c).card / (J : ℝ)) := hsum
    _ ≤ η + (M / q) * ∑ c, outside c := by
      rw [mul_sum]
      exact add_le_add_left (sum_le_sum fun c _ => hpenalty c) _
    _ ≤ η + (M / q) * ∑ c, |δ c| := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hM hq.le)
      apply sum_le_sum
      intro c _
      change 2*q - intervalOverlap q (m c) (m' c) ≤ |m c-m' c|
      rw [uncovered_length]
      exact min_le_right _ _
    _ ≤ η + (M * Real.sqrt (Fintype.card D) / (ν / Real.sqrt N)) * ‖m - m'‖ := by
      have H := mul_le_mul_of_nonneg_left (sum_abs_le δ) (div_nonneg hM hq.le)
      dsimp [δ,q] at H ⊢
      linarith only [H, show (M / (ν / Real.sqrt N)) *
        (Real.sqrt (Fintype.card D) * ‖m - m'‖) =
        (M * Real.sqrt (Fintype.card D) / (ν / Real.sqrt N)) * ‖m - m'‖ by ring]


end KM.V3.Comparison
