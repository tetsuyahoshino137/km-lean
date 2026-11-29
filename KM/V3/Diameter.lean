import KM.ProductTV
import KM.V3.ProofTargets
import KM.V3.Averaging
import KM.V3.SmallNoise
import KM.V3.RuleAverages

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Geometry
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)]

private theorem sum_two_endpoints (F : ℕ → ℝ) (n : ℕ) (h0 : F 0 = 0) (hn : F (n+1) = 0) :
    (∑ j : Fin (n+1), (F (j.val+1) + F j.val)) = 2 * ∑ j : Fin n, F (j.val+1) := by
  rw [Finset.sum_add_distrib]
  conv_lhs => lhs; rw [Fin.sum_univ_castSucc]
  conv_lhs => rhs; rw [Fin.sum_univ_succ]
  simp [h0, hn, two_mul]

/-- The endpoint cumulative differences vanish; every interior one is counted twice. -/
theorem tv_le_cumulative (j : I) (p q : A j → ℝ) (hp : IsProbability p)
    (hq : IsProbability q) (hm : 0 < Fintype.card (A j)) :
    tv p q ≤ ∑ l : Cut A j, |cum j p l - cum j q l| := by
  let F := fun k => |prefixMass j p k - prefixMass j q k|
  have hd (l : Fin (Fintype.card (A j))) :
      |p ((enum j).symm l) - q ((enum j).symm l)| ≤ F (l.val+1) + F l.val := by
    dsimp [F]
    rw [prefixMass_succ j p l.val l.isLt, prefixMass_succ j q l.val l.isLt]
    set x := prefixMass j p l.val - prefixMass j q l.val
    have he : p ((enum j).symm l) - q ((enum j).symm l) =
        ((prefixMass j p l.val + p ((enum j).symm l)) -
         (prefixMass j q l.val + q ((enum j).symm l))) - x := by dsimp [x]; ring
    conv_lhs => rw [he]
    exact abs_sub _ _
  have h0 : F 0 = 0 := by simp [F, prefixMass]
  have hm0 : F (Fintype.card (A j)) = 0 := by simp [F, prefixMass_card, hp.2, hq.2]
  have hends : (∑ l : Fin (Fintype.card (A j)), (F (l.val+1) + F l.val)) =
      2 * ∑ l : Cut A j, F (l.val+1) := by
    have generic (n : ℕ) (hn : 0 < n) (he : F n = 0) :
        (∑ l : Fin n, (F (l.val+1) + F l.val)) = 2 * ∑ l : Fin (n-1), F (l.val+1) := by
      cases n with
      | zero => omega
      | succ m => exact sum_two_endpoints F m h0 he
    exact generic _ hm hm0
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hd l)
  rw [Equiv.sum_comp (enum j).symm (fun a => |p a - q a|), hends] at hsum
  have hcut (l : Cut A j) : F (l.val + 1) = |cum j p l - cum j q l| := by
    rw [← prefixMass_cut j p l, ← prefixMass_cut j q l]
  simp_rw [hcut] at hsum
  unfold tv
  linarith

end KM.V3.Geometry

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

include D in
theorem coord_card_pos : 0 < Fintype.card (Coord A) := by
  obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (by have := D.hI; omega)
  exact Fintype.card_pos_iff.mpr ⟨⟨i, ⟨0, by have := D.hA i; omega⟩⟩⟩

theorem diameterTwoStatement_proved : D.DiameterTwoStatement := by
  intro σ σ' x ρ hρ
  dsimp only
  let v := D.cumulativeVector σ x - D.cumulativeVector σ' x
  have hprod : tv (D.productAverage σ x) (D.productAverage σ' x) ≤
      ∑ i, tv (D.averageAction σ x i) (D.averageAction σ' x i) :=
    tv_jointLaw_le_sum (D.averageAction_isProbability σ x) (D.averageAction_isProbability σ' x)
  have h1 : tv (D.productAverage σ x) (D.productAverage σ' x) ≤ ∑ c, |v c| := by
    apply hprod.trans
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro i _
    have hf (l : Cut A i) : v ⟨i,l⟩ = cum i (D.averageAction σ x i) l - cum i (D.averageAction σ' x i) l := by
      change D.Z σ x ⟨i,l⟩ - D.Z σ' x ⟨i,l⟩ = _
      rw [D.Z_eq_cumulative, D.Z_eq_cumulative]
    simp_rw [hf]
    exact tv_le_cumulative i _ _ (D.averageAction_isProbability σ x i)
      (D.averageAction_isProbability σ' x i) (by have := D.hA i; omega)
  have hd : 0 < Real.sqrt (Fintype.card (Coord A)) := Real.sqrt_pos.2 (by exact_mod_cast D.coord_card_pos)
  intro h
  refine ⟨h1, Comparison.sum_abs_le v, mul_lt_mul_of_pos_left h hd, ?_⟩
  field_simp [hd.ne']

end KM.V3.Prior.Data
