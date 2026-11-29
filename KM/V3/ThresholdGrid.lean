import KM.V3.Response
import KM.V3.ProofTargets

noncomputable section

open scoped BigOperators
open Classical MeasureTheory Set

namespace KM.V3.Geometry

variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)]

private theorem index_eq_of_tests (b : ℝ) (w : Coord A → ℝ) (j : I) (r s : ℝ)
    (hh : ∀ l, (r ≤ theta b w j l ↔ s ≤ theta b w j l)) :
    thresholdIndex b w j r = thresholdIndex b w j s := by
  have hs : ∀ n, thresholdIndex b w j r ≤ n ↔ thresholdIndex b w j s ≤ n := by
    intro n
    simp only [index_iff, hh]
  exact le_antisymm ((hs _).mpr le_rfl) ((hs _).mp le_rfl)

/-- Away from intervals of radius half a grid step about the thresholds,
the midpoint and the point name the same action. -/
theorem threshold_grid_tv (b : ℝ) (w : Coord A → ℝ) (j : I) (hm : 0 < Fintype.card (A j))
    {J : ℕ} (hJ : 0 < J) (μ : Fin J → DiscreteProb (A j))
    (hμ : ∀ k, (∀ l, signal k ≠ theta b w j l) →
      ∀ a : A j, (enum j a).val = thresholdIndex b w j (signal k) → μ k a = 1) :
    tv (fun a => (∑ k, μ k a) / J) (phi b w j) ≤ (Fintype.card (Cut A j) : ℝ) / J := by
  have hj : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  let p := fun a => (∑ k, μ k a) / J
  have hp : IsProbability p := by
    refine ⟨fun a => div_nonneg (Finset.sum_nonneg fun k _ => (μ k).nonneg a) hj.le, ?_⟩
    unfold p
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [DiscreteProb.finite_total, hj.ne']
  obtain ⟨S, hS⟩ := tv_as_event p _ hp (phi_probability b w j hm)
  let W := ⋃ a ∈ S, fiber b w j a
  let R := 1 / (2 * (J : ℝ))
  let strip := fun l : Cut A j => Icc (theta b w j l - R) (theta b w j l + R)
  let G := Icc (0:ℝ) 1 ∩ ⋃ l : Cut A j, strip l
  let u := fun k => ∑ a ∈ S, μ k a
  have subW : W ⊆ Icc 0 1 := by
    intro r hr
    obtain ⟨a, ha⟩ := mem_iUnion.mp hr
    obtain ⟨_,hf⟩ := mem_iUnion.mp ha
    exact hf.1
  have hu (k : Fin J) : u k ∈ Icc 0 1 := by
    refine ⟨Finset.sum_nonneg fun a _ => (μ k).nonneg a, ?_⟩
    exact (Finset.sum_le_univ_sum_of_nonneg (fun a => (μ k).nonneg a)).trans_eq (μ k).finite_total
  have key (k : Fin J) (s : ℝ) (hs : s ∈ cell k) (hout : s ∉ G) :
      (if s ∈ W then (1:ℝ) else 0) = u k := by
    let θ := theta b w j
    have hs0 := Ioc_subset_Icc_self (cell_unit hJ k hs)
    have hfar (l : Cut A j) : s < θ l - R ∨ θ l + R < s := by
      have hn : s ∉ strip l := fun h => hout ⟨hs0, mem_iUnion.mpr ⟨l,h⟩⟩
      change ¬ (_ ≤ s ∧ s ≤ _) at hn
      grind
    have hmid := abs_le.mp (cell_midpoint hJ k hs)
    change -R ≤ signal k - s ∧ signal k - s ≤ R at hmid
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hcmp (l : Cut A j) : (s < θ l ∧ signal k < θ l) ∨ (θ l < s ∧ θ l < signal k) := by
      rcases hfar l with h|h <;> [left; right] <;> constructor <;> linarith [hmid.1,hmid.2]
    have he : thresholdIndex b w j s = thresholdIndex b w j (signal k) := by
      apply index_eq_of_tests
      intro l
      rcases hcmp l with ⟨h,h'⟩ | ⟨h,h'⟩
      · exact iff_of_true h.le h'.le
      · exact iff_of_false (not_le.mpr h) (not_le.mpr h')
    let a := (enum j).symm ⟨_, index_lt b w j (signal k) hm⟩
    have ha : (enum j a).val = thresholdIndex b w j (signal k) := by simp [a]
    have hone := hμ k (fun l => (hcmp l).elim (fun t => t.2.ne) (fun t => t.2.ne')) a ha
    have hpoint (z : A j) : μ k z = if z = a then 1 else 0 := by
      by_cases hz : z = a
      · simpa [hz] using hone
      · have ht := two_coordinates_le_one (show IsProbability (μ k).mass from
          ⟨(μ k).nonneg, (μ k).finite_total⟩) hz
        simp only [if_neg hz]
        linarith [(μ k).nonneg z]
    have hreg : s ∈ W ↔ a ∈ S := by
      constructor
      · intro hh
        obtain ⟨z,hz⟩ := mem_iUnion.mp hh
        obtain ⟨hzS,hfib⟩ := mem_iUnion.mp hz
        have hza : z = a := (enum j).injective (Fin.ext (hfib.2.symm.trans (he.trans ha.symm)))
        simpa [hza] using hzS
      · exact fun h => mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨h,hs0,he.trans ha.symm⟩⟩
    simp only [u, hpoint, hreg]
    simp
  have hl (k : Fin J) : |u k / J - volume.real (cell k ∩ W)| ≤ volume.real (cell k ∩ G) := by
    have hh := local_mass_bound ((cell_unit hJ k).trans Ioc_subset_Icc_self) (hu k) (key k)
    rw [cell_mass hJ] at hh
    simpa [div_eq_mul_inv] using hh
  have hbound : volume.real G ≤ (Fintype.card (Cut A j) : ℝ) / J := by
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hs (l : Cut A j) : volume.real (strip l) = 1 / (J : ℝ) := by
      rw [show strip l = Icc _ _ from rfl, Real.volume_real_Icc_of_le (by linarith)]
      dsimp [R]; ring
    calc
      _ ≤ volume.real (⋃ l : Cut A j, strip l) := measureReal_mono inter_subset_right
        (isCompact_iUnion (fun l : Cut A j => (show IsCompact (strip l) from isCompact_Icc))).measure_lt_top.ne
      _ ≤ ∑ l, volume.real (strip l) := measureReal_iUnion_fintype_le _
      _ = _ := by simp [hs, div_eq_mul_inv]
  rw [hS, sum_fibers]
  have hdis : (∑ a ∈ S, p a) = (∑ k, u k) / J := by
    unfold p u
    rw [← Finset.sum_div, Finset.sum_comm]
  rw [hdis]
  change (∑ k, u k) / J - volume.real W ≤ _
  rw [← sum_cells hJ W subW, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k, |u k / J - volume.real (cell k ∩ W)| :=
      Finset.sum_le_sum fun k _ => le_abs_self _
    _ ≤ ∑ k, volume.real (cell k ∩ G) := Finset.sum_le_sum fun k _ => hl k
    _ = _ := sum_cells hJ G inter_subset_left
    _ ≤ _ := hbound

end KM.V3.Geometry

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem phiHat_bound_of_threshold (σ : D.Strategy) (x : D.Large) (i j : I) (hji : j ≠ i)
    (h : ∀ r : Fin D.J, (∀ l, signal r ≠ theta D.b (D.X σ x.val) j l) →
      ∀ a : A j, (enum j a).val = thresholdIndex D.b (D.X σ x.val) j (signal r) →
        σ j (D.threshold j x i hji.symm r) a = 1) :
    tv (D.phiHat σ x i j hji) (phi D.b (D.X σ x.val) j) ≤
      2 * (Fintype.card (A j) - 1 : ℝ) / D.J := by
  have hcard := D.hA j
  have H := threshold_grid_tv D.b (D.X σ x.val) j (by omega) D.J_pos
    (fun r => σ j (D.threshold j x i hji.symm r)) h
  calc
    _ ≤ (Fintype.card (Cut A j) : ℝ) / D.J := H
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D.J)
      simp only [Cut, Fintype.card_fin, Nat.cast_sub (show 1 ≤ Fintype.card (A j) by omega), Nat.cast_one]
      have h2 : (2:ℝ) ≤ Fintype.card (A j) := by exact_mod_cast hcard
      linarith

end KM.V3.Prior.Data
