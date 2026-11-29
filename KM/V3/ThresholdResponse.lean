import KM.V3.ThresholdScores
import KM.V3.AddedResponse
import KM.V3.Threshold

noncomputable section
open scoped BigOperators
open Classical
namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem threshold_of_bne (h : D.Valid) (σ : D.Strategy) (hσ : (D.elaboration h).IsBNE σ)
    (x : D.Large) (i j : I) (hj : j ≠ i) (r : Fin D.J)
    (hne : ∀ l, signal r ≠ theta D.b (D.X σ x.val) j l) (a : A j)
    (ha : (enum j a).val = thresholdIndex D.b (D.X σ x.val) j (signal r)) :
    σ j (D.threshold j x i hj.symm r) a = 1 := by
  let m := Fintype.card (A j)
  let R (u : A j) := (enum j u).val
  let θ := theta D.b (D.X σ x.val) j
  let hit := Finset.univ.filter fun l : Cut A j => signal r ≤ θ l
  have hρ (l : Cut A j) : σ i (D.compare i x j hj r l) (D.designatedOne i) =
      if l ∈ hit then 1 else 0 := by
    let μ := σ i (D.compare i x j hj r l)
    have he := D.compare_of_bne h σ hσ x i j hj r l
    by_cases hh : l ∈ hit
    · rw [if_pos hh]
      exact he.1 (lt_of_le_of_ne (Finset.mem_filter.mp hh).2 (hne l))
    · rw [if_neg hh]
      have ht : θ l < signal r := lt_of_not_ge (fun he => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
      have hz : μ (D.designatedZero i) = 1 := he.2 ht
      have hmass := two_coordinates_le_one (p := μ.mass) ⟨μ.nonneg, μ.finite_total⟩ (D.designated_distinct i)
      exact le_antisymm (by change μ (D.designatedOne i) ≤ 0; linarith) (μ.nonneg _)
  let value (u : A j) := if hk : R u < m-1 then
      ((m : ℝ) - ((R u : ℝ)+1)) * (if (⟨R u,hk⟩ : Cut A j) ∈ hit then 1 else 0)
    else 1/2
  have hnum (u : A j) : D.numerator D.pi σ j (D.threshold j x i hj.symm r) u =
      D.kappa / m * value u := by
    rw [D.threshold_numerator σ i j hj x r u]
    simp only [hρ]
    rfl
  have hm : 2 ≤ m := D.hA j
  have hpos : 0 < D.kappa / m := div_pos (D.kappa_pos x) (Nat.cast_pos.mpr (by omega))
  apply D.pure_of_num_unique h σ hσ
  intro c hca
  rw [hnum,hnum]
  apply mul_lt_mul_of_pos_left _ hpos
  have hr : R c ≠ R a := fun he => hca ((enum j).injective (Fin.ext he))
  have hRm : R c < m := (enum j c).isLt
  have hAm : R a < m := (enum j a).isLt
  change R a = (if hh : hit.Nonempty then (hit.min' hh).val else m-1) at ha
  by_cases hh : hit.Nonempty
  · let l := hit.min' hh
    have ha' : R a = l.val := by simpa only [dif_pos hh] using ha
    have hla : R a < m - 1 := ha' ▸ l.isLt
    have hhit : (⟨R a,hla⟩ : Cut A j) ∈ hit := by
      have he : (⟨R a,hla⟩ : Cut A j) = l := Fin.ext ha'
      rw [he]; exact hit.min'_mem hh
    have hvalue : value a = (m : ℝ) - (R a + 1 : ℝ) := by simp [value,hla,hhit]
    rw [hvalue]
    have hdiff : (R a : ℝ) + 2 ≤ m := by exact_mod_cast (show R a + 2 ≤ m by omega)
    by_cases hcl : R c < m - 1
    · let lc : Cut A j := ⟨R c,hcl⟩
      by_cases hch : lc ∈ hit
      · have hmin : l.val ≤ lc.val := hit.min'_le lc hch
        have hlt : R a < R c := by change l.val ≤ R c at hmin; omega
        have hlt' : (R a : ℝ) < R c := by exact_mod_cast hlt
        simp only [value,dif_pos hcl,show (⟨R c,hcl⟩ : Cut A j) ∈ hit from hch,if_true,mul_one]
        linarith
      · simp only [value,dif_pos hcl,if_neg (show (⟨R c,hcl⟩ : Cut A j) ∉ hit from hch),mul_zero]
        linarith
    · simp only [value,dif_neg hcl]
      linarith
  · have ha' : R a = m - 1 := by simpa only [dif_neg hh] using ha
    have hc : R c < m - 1 := by omega
    have hnot : (⟨R c,hc⟩ : Cut A j) ∉ hit := fun he => hh ⟨_,he⟩
    have hal : ¬R a < m-1 := by omega
    simp [value,hc,hnot,hal]

end KM.V3.Prior.Data
