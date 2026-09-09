import KM.LabelCounting
import KM.Probe

/-! Midpoint quantile labels, 260908main5.tex line 1421. -/
noncomputable section
open scoped BigOperators
namespace KM.OutputLabels
attribute [local instance] Classical.propDecidable

def cumulative {N : ℕ} (r : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ a, if a.val < n then r a else 0

theorem cumulative_zero {N : ℕ} (r : Fin N → ℝ) : cumulative r 0 = 0 := by
  simp [cumulative]

theorem cumulative_total {N : ℕ} (r : Fin N → ℝ) : cumulative r N = ∑ a, r a := by
  simp [cumulative]

theorem cumulative_nonneg {N : ℕ} (r : Fin N → ℝ) (hr : IsProbability r) (n : ℕ) :
    0 ≤ cumulative r n := by
  apply Finset.sum_nonneg
  intro a _
  dsimp only
  split_ifs <;> simp_all [hr.1]

theorem cumulative_le_one {N : ℕ} (r : Fin N → ℝ) (hr : IsProbability r) (n : ℕ) :
    cumulative r n ≤ 1 := by
  rw [← hr.2]
  apply Finset.sum_le_sum
  intro a _
  dsimp only
  split_ifs <;> simp_all [hr.1]

theorem cumulative_mono {N : ℕ} (r : Fin N → ℝ) (hr : IsProbability r) :
    Monotone (cumulative r) := by
  intro n m hnm
  apply Finset.sum_le_sum
  intro a _
  dsimp only
  split_ifs with hn hm hm
  · rfl
  · omega
  · exact hr.1 a
  · rfl

def quantileIndex {k : ℕ} (r : Fin (k+1) → ℝ) (hr : IsProbability r)
    (u : ℝ) (hu : u < 1) : Fin (k+1) :=
  (Finset.univ.filter (fun a => u < cumulative r (a.val+1))).min' (by
    refine ⟨Fin.last k, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
    simpa only [cumulative_total, hr.2] using hu)

theorem quantileIndex_le_iff {k : ℕ} (r : Fin (k+1) → ℝ)
    (hr : IsProbability r) (u : ℝ) (hu : u < 1) (a : Fin (k+1)) :
    quantileIndex r hr u hu ≤ a ↔ u < cumulative r (a.val+1) := by
  constructor
  · intro h
    have hmem := (Finset.univ.filter
      (fun a : Fin (k+1) => u < cumulative r (a.val+1))).min'_mem
        (by refine ⟨Fin.last k, ?_⟩; simpa [cumulative_total, hr.2] using hu)
    have hp := (Finset.mem_filter.mp hmem).2
    exact hp.trans_le (cumulative_mono r hr (Nat.add_le_add_right h 1))
  · intro h
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩

theorem midpoint_lt_one {Q : ℕ} (hQ : 0 < Q) (n : Fin Q) : midpoint Q n.val < 1 := by
  have hQr : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  unfold midpoint
  apply (div_lt_iff₀ hQr).mpr
  have hn : (n.val : ℝ) + 1 ≤ Q := by exact_mod_cast n.isLt
  linarith

def quantileLaw {k : ℕ} (r : Fin (k+1) → ℝ) (hr : IsProbability r)
    (Q : ℕ) (hQ : 0 < Q) : Fin (k+1) → ℝ :=
  fun a => (∑ n : Fin Q, if a = quantileIndex r hr (midpoint Q n.val)
    (midpoint_lt_one hQ n) then 1 else 0) / Q

theorem quantileLaw_isProbability {k : ℕ} (r : Fin (k+1) → ℝ)
    (hr : IsProbability r) (Q : ℕ) (hQ : 0 < Q) :
    IsProbability (quantileLaw r hr Q hQ) := by
  constructor
  · intro a
    apply div_nonneg _ (Nat.cast_nonneg Q)
    exact Finset.sum_nonneg (fun n _ => by split_ifs <;> norm_num)
  · unfold quantileLaw
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [ne_of_gt hQ]

theorem quantileLaw_cumulative {k : ℕ} (r : Fin (k+1) → ℝ)
    (hr : IsProbability r) (Q : ℕ) (hQ : 0 < Q) (a : Fin (k+1)) :
    cumulative (quantileLaw r hr Q hQ) (a.val+1) =
      (∑ n : Fin Q, if midpoint Q n.val < cumulative r (a.val+1)
        then 1 else 0) / Q := by
  have hleft : cumulative (quantileLaw r hr Q hQ) (a.val+1) =
      (∑ b : Fin (k+1), ∑ n : Fin Q, if b.val < a.val+1 then
        (if b = quantileIndex r hr (midpoint Q n.val) (midpoint_lt_one hQ n)
          then (1 : ℝ) else 0) else 0) / Q := by
    unfold cumulative quantileLaw
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b.val < a.val+1 <;> simp [hb]
  rw [hleft, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  let p := quantileIndex r hr (midpoint Q n.val) (midpoint_lt_one hQ n)
  have hs : (∑ b : Fin (k+1), if b.val < a.val+1 then
      (if b = p then (1 : ℝ) else 0) else 0) = if p ≤ a then 1 else 0 := by
    rw [Finset.sum_eq_single p]
    · have hi : p.val < a.val+1 ↔ p ≤ a := by omega
      simp [hi]
    · intro b _ hbp
      simp [hbp]
    · simp
  rw [hs]
  exact if_congr (quantileIndex_le_iff r hr _ _ a) rfl rfl

theorem quantileLaw_cumulative_error {k : ℕ} (r : Fin (k+1) → ℝ)
    (hr : IsProbability r) (Q : ℕ) (hQ : 0 < Q) (a : Fin (k+1)) :
    |cumulative (quantileLaw r hr Q hQ) (a.val+1)-cumulative r (a.val+1)| ≤ 1/Q := by
  rw [quantileLaw_cumulative]
  apply probe_average_error hQ (cumulative_nonneg r hr _) (cumulative_le_one r hr _)
  intro n
  by_cases hn : midpoint Q n.val < cumulative r (a.val+1)
  · simp only [if_pos hn]
    refine ⟨by norm_num, le_rfl, ?_, by norm_num⟩
    intro _
    exact sub_nonneg.mpr hn.le
  · simp only [if_neg hn]
    refine ⟨le_rfl, by norm_num, by norm_num, ?_⟩
    intro _
    exact sub_nonpos.mpr (le_of_not_gt hn)

private def extendByZero {N : ℕ} (f : Fin N → ℝ) (n : ℕ) : ℝ :=
  if h : n < N then f ⟨n, h⟩ else 0

private theorem extend_sum {N : ℕ} (f : Fin N → ℝ) :
    (∑ n ∈ Finset.range N, extendByZero f n) = ∑ a, f a := by
  rw [Finset.sum_range]
  simp [extendByZero]

private theorem cumulative_eq_extend_sum {N : ℕ} (f : Fin N → ℝ)
    (n : ℕ) (hn : n ≤ N) :
    cumulative f n = ∑ l ∈ Finset.range n, extendByZero f l := by
  have heq : cumulative f n = ∑ l ∈ Finset.range N,
      if l < n then extendByZero f l else 0 := by
    rw [Finset.sum_range]
    simp [cumulative, extendByZero]
  rw [heq, ← Finset.sum_filter]
  congr 1
  ext l
  simp
  omega

private theorem sum_abs_le_partial_sums (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, |f n|) ≤ |∑ n ∈ Finset.range N, f n| +
      2 * ∑ n ∈ Finset.range N, |∑ l ∈ Finset.range n, f l| := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    have habs : |f N| ≤ |(∑ n ∈ Finset.range N, f n)+f N| +
        |∑ n ∈ Finset.range N, f n| := by
      have h := abs_sub ((∑ n ∈ Finset.range N, f n)+f N)
        (∑ n ∈ Finset.range N, f n)
      simpa only [add_sub_cancel_left] using h
    linarith

private theorem finite_sum_abs_le_cumulative {N : ℕ} (f : Fin N → ℝ) :
    (∑ a, |f a|) ≤ |∑ a, f a| + 2 * ∑ n ∈ Finset.range N, |cumulative f n| := by
  have h := sum_abs_le_partial_sums (extendByZero f) N
  have habs : (∑ n ∈ Finset.range N, |extendByZero f n|) = ∑ a, |f a| := by
    rw [Finset.sum_range]
    simp [extendByZero]
  have hc : (∑ n ∈ Finset.range N, |∑ l ∈ Finset.range n, extendByZero f l|) =
      ∑ n ∈ Finset.range N, |cumulative f n| := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [cumulative_eq_extend_sum f n (Finset.mem_range.mp hn).le]
  rwa [habs, extend_sum, hc] at h

theorem cumulative_sub {N : ℕ} (p q : Fin N → ℝ) (n : ℕ) :
    cumulative (fun a => p a-q a) n = cumulative p n-cumulative q n := by
  unfold cumulative
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> ring

/-- For k+1 ordered actions, errors at the k interior cumulative cutoffs
bound total variation by their sum. -/
theorem tv_le_of_cumulative_error {k : ℕ} (p q : Fin (k+1) → ℝ)
    (hp : IsProbability p) (hq : IsProbability q) (δ : ℝ)
    (hδ : ∀ a : Fin k,
      |cumulative p (a.val+1)-cumulative q (a.val+1)| ≤ δ) :
    tv p q ≤ k*δ := by
  let d : Fin (k+1) → ℝ := fun a => p a-q a
  have htotal : (∑ a, d a) = 0 := by simp [d, Finset.sum_sub_distrib, hp.2, hq.2]
  have h := finite_sum_abs_le_cumulative d
  rw [htotal, abs_zero, zero_add, Finset.sum_range_succ'] at h
  simp only [cumulative_zero, abs_zero, add_zero] at h
  have hc : (∑ n ∈ Finset.range k, |cumulative d (n+1)|) ≤ (k : ℝ)*δ := by
    calc
      (∑ n ∈ Finset.range k, |cumulative d (n+1)|) ≤ ∑ _n ∈ Finset.range k, δ := by
        apply Finset.sum_le_sum
        intro n hn
        simpa only [d, cumulative_sub] using hδ ⟨n, Finset.mem_range.mp hn⟩
      _ = (k : ℝ)*δ := by simp
  change (∑ a, |p a-q a|)/2 ≤ k*δ
  change (∑ a, |p a-q a|) ≤ 2 * (∑ n ∈ Finset.range k, |cumulative d (n+1)|) at h
  linarith

theorem quantileLaw_tv_error {k : ℕ} (r : Fin (k+1) → ℝ)
    (hr : IsProbability r) (Q : ℕ) (hQ : 0 < Q) :
    tv (quantileLaw r hr Q hQ) r ≤ k / Q := by
  have h := tv_le_of_cumulative_error (quantileLaw r hr Q hQ) r
    (quantileLaw_isProbability r hr Q hQ) hr (1/Q)
    (fun a => quantileLaw_cumulative_error r hr Q hQ a.castSucc)
  simpa only [mul_one_div] using h

theorem correct_clean_flag {F Fhat u γ D : ℝ}
    (happrox : |Fhat-F| ≤ γ) (hclean : γ < |u-F|)
    (hBR : BinaryBestResponse D (Fhat-u)) : D = if u < F then 1 else 0 := by
  have hlo := (abs_le.mp happrox).1
  have hhi := (abs_le.mp happrox).2
  by_cases h : u < F
  · rw [if_pos h]
    rw [abs_of_neg (sub_neg.mpr h)] at hclean
    apply binaryBestResponse_eq_one hBR
    linarith
  · rw [if_neg h]
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at hclean
    apply binaryBestResponse_eq_zero hBR
    linarith

/-- Approximate cumulative circuits and ordinary binary flag incentives
give exactly the common step pattern needed by `clean_label_joint_law`. -/
theorem clean_flags_are_quantile {k : ℕ} (r : Fin (k+1) → ℝ)
    (hr : IsProbability r) (Q : ℕ) (hQ : 0 < Q) (γ : ℝ) (n : Fin Q)
    (hn : n ∉ uncleanLabels Q (fun a : Fin k => cumulative r (a.val+1)) γ)
    (Fhat : Fin k → ℝ) (D : ℕ → ℝ)
    (happrox : ∀ a, |Fhat a-cumulative r (a.val+1)| ≤ γ)
    (hBR : ∀ a, BinaryBestResponse (D a.val) (Fhat a-midpoint Q n.val)) :
    ∀ l, l < k → D l = if
      (quantileIndex r hr (midpoint Q n.val) (midpoint_lt_one hQ n)).val ≤ l
      then 1 else 0 := by
  intro l hl
  let a : Fin k := ⟨l, hl⟩
  have hclean : γ < |midpoint Q n.val-cumulative r (l+1)| := by
    apply lt_of_not_ge
    intro h
    apply hn
    exact (mem_uncleanLabels Q _ γ n).mpr ⟨a, h⟩
  have hflag := correct_clean_flag (happrox a) hclean (hBR a)
  have hiff := quantileIndex_le_iff r hr (midpoint Q n.val)
    (midpoint_lt_one hQ n) a.castSucc
  change ((quantileIndex r hr (midpoint Q n.val) (midpoint_lt_one hQ n)).val ≤ l ↔
    midpoint Q n.val < cumulative r (l+1)) at hiff
  change D l = if midpoint Q n.val < cumulative r (l+1) then 1 else 0 at hflag
  exact hflag.trans (if_congr hiff.symm rfl rfl)

/-- The paper's output-label error constant.  At clean labels the kernel
is the forced quantile point mass; at every other label its law is arbitrary.
The separate score lemma supplies the clean-law premise for the incentive
construction, once its common flag pattern has been established. -/
theorem output_label_error_bound {k : ℕ} (r : Fin (k+1) → ℝ)
    (hr : IsProbability r) (Q : ℕ) (hQ : 0 < Q) (γ : ℝ) (hγ : 0 ≤ γ)
    (q : Fin Q → Fin (k+1) → ℝ) (hq : ∀ n, IsProbability (q n))
    (hclean : ∀ n, n ∉ uncleanLabels Q
      (fun a : Fin k => cumulative r (a.val+1)) γ →
      q n = fun a => if a = quantileIndex r hr (midpoint Q n.val)
        (midpoint_lt_one hQ n) then 1 else 0) :
    tv (actionMeasure (fun _ : Fin Q => 1/(Q : ℝ)) q) r ≤
      2*k*γ + 3*k/Q := by
  let ideal : Fin Q → Fin (k+1) → ℝ := fun n a =>
    if a = quantileIndex r hr (midpoint Q n.val) (midpoint_lt_one hQ n) then 1 else 0
  have hideal : ∀ n, IsProbability (ideal n) := by
    intro n
    constructor
    · intro a
      dsimp [ideal]
      split_ifs <;> norm_num
    · simp [ideal]
  have hmix : actionMeasure (fun _ : Fin Q => 1/(Q : ℝ)) ideal =
      quantileLaw r hr Q hQ := by
    funext a
    unfold actionMeasure quantileLaw
    rw [← Finset.mul_sum]
    ring
  have hbad := label_mixture_tv_le_bad_mass (fun _ : Fin Q => 1/(Q : ℝ))
    (fun _ => by positivity) q ideal hq hideal
    (uncleanLabels Q (fun a : Fin k => cumulative r (a.val+1)) γ) hclean
  rw [hmix] at hbad
  have hcount := unclean_fraction_paper_bound Q hQ
    (fun a : Fin k => cumulative r (a.val+1)) γ hγ
  simp only [Fintype.card_fin] at hcount
  have hbad' : tv (actionMeasure (fun _ : Fin Q => 1/(Q : ℝ)) q)
      (quantileLaw r hr Q hQ) ≤ 2*k*γ + 2*k/Q := by
    have heq : (∑ _n ∈ uncleanLabels Q
        (fun a : Fin k => cumulative r (a.val+1)) γ, 1/(Q : ℝ)) =
        ((uncleanLabels Q (fun a : Fin k => cumulative r (a.val+1)) γ).card : ℝ)/Q := by
      simp [div_eq_mul_inv]
    rw [heq] at hbad
    exact hbad.trans hcount
  have htriangle := tv_triangle (actionMeasure (fun _ : Fin Q => 1/(Q : ℝ)) q)
    (quantileLaw r hr Q hQ) r
  have hquantile := quantileLaw_tv_error r hr Q hQ
  simp only [mul_div_assoc] at hbad' ⊢
  linarith

#print axioms quantileLaw_tv_error
#print axioms output_label_error_bound
#print axioms clean_flags_are_quantile

end KM.OutputLabels
