import KM.V3.NoiseProbability

noncomputable section
namespace KM.V3.Geometry
open scoped BigOperators

variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)]

/-- The cumulative mass after k actions, including both endpoints. -/
def prefixMass (j : I) (p : A j → ℝ) (k : ℕ) : ℝ :=
  ∑ a, if (enum j a).val < k then p a else 0

theorem prefixMass_succ (j : I) (p : A j → ℝ) (k : ℕ) (hk : k < Fintype.card (A j)) :
    prefixMass j p (k+1) = prefixMass j p k + p ((enum j).symm ⟨k,hk⟩) := by
  classical
  let a₀ := (enum j).symm ⟨k,hk⟩
  have hr (a : A j) : (enum j a).val = k ↔ a = a₀ := by
    constructor
    · intro e; apply (enum j).injective; simp [a₀, Fin.ext_iff, e]
    · rintro rfl; simp [a₀]
  have h (a : A j) : (if (enum j a).val < k + 1 then p a else 0) =
      (if (enum j a).val < k then p a else 0) + (if a = a₀ then p a else 0) := by
    by_cases hlt : (enum j a).val < k
    · simp [hlt, Nat.lt_succ_of_lt hlt, ← hr, hlt.ne]
    · by_cases he : (enum j a).val = k
      · simp only [if_pos ((hr a).1 he), if_neg hlt, if_pos (show (enum j a).val < k + 1 by omega), zero_add]
      · simp [hlt, show ¬ (enum j a).val < k+1 by omega, ← hr, he]
  simp only [prefixMass, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, a₀]

theorem prefixMass_card (j : I) (p : A j → ℝ) :
    prefixMass j p (Fintype.card (A j)) = ∑ a, p a := by simp [prefixMass]

theorem prefixMass_cut (j : I) (p : A j → ℝ) (l : Cut A j) :
    prefixMass j p (l.val + 1) = cum j p l := by
  classical
  simp only [prefixMass, cum, first, Nat.lt_succ_iff]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp_all

theorem cum_injective (j : I) {p q : A j → ℝ}
    (hp : IsProbability p) (hq : IsProbability q) (h : ∀ l, cum j p l = cum j q l) : p = q := by
  have hall (k : ℕ) (hk : k ≤ Fintype.card (A j)) : prefixMass j p k = prefixMass j q k := by
    by_cases he : k = Fintype.card (A j)
    · simp [he, prefixMass_card, hp.2, hq.2]
    cases k with
    | zero => simp [prefixMass]
    | succ k =>
      let l : Cut A j := ⟨k,by omega⟩
      simpa only [← prefixMass_cut, l] using h l
  funext a
  let k := (enum j a).val
  have hk : k < Fintype.card (A j) := (enum j a).isLt
  have hnext := hall (k+1) hk
  rw [prefixMass_succ _ _ _ hk, prefixMass_succ _ _ _ hk, hall _ hk.le] at hnext
  simpa [k] using add_left_cancel hnext

variable {N J : ℕ}

private theorem biasBoundary_last (b ν : ℝ) (ξ : Fin N → Coord A → Fin J) (j : I)
    (hm : 0 < Fintype.card (A j)) : biasBoundary b ν ξ j (Fintype.card (A j)) = 1 := by
  simp [biasBoundary, hm.ne']

theorem bias_cumulative (b ν : ℝ) (ξ : Fin N → Coord A → Fin J) (j : I) (k : ℕ)
    (hk : k ≤ Fintype.card (A j)) :
    prefixMass j (biasMass b ν ξ j) k = biasBoundary b ν ξ j k := by
  induction k with
  | zero => simp [prefixMass, biasBoundary]
  | succ k ih =>
    rw [prefixMass_succ j _ k hk, ih (Nat.le_of_succ_le hk)]
    simp [biasMass]

theorem bias_total (b ν : ℝ) (ξ : Fin N → Coord A → Fin J) (j : I)
    (hm : 0 < Fintype.card (A j)) : ∑ a, biasMass b ν ξ j a = 1 := by
  rw [← prefixMass_card, bias_cumulative _ _ _ _ _ le_rfl, biasBoundary_last _ _ _ _ hm]

theorem bias_cum_cut (b ν : ℝ) (ξ : Fin N → Coord A → Fin J) (j : I) (l : Cut A j) :
    cum j (biasMass b ν ξ j) l = bias b ν ξ j l := by
  have hk : l.val + 1 ≤ Fintype.card (A j) := l.isLt.trans_le (Nat.sub_le _ _)
  rw [← prefixMass_cut, bias_cumulative _ _ _ _ _ hk]
  simp [biasBoundary, l.isLt]

variable [Fintype I]

theorem bias_positive (b ν : ℝ) (hb : 0 < b) (hb' : b ≤ 1) (hν : 0 ≤ ν)
    (ξ : Fin N → Coord A → Fin J) (hξ : small b ν ξ) (j : I) (a : A j) :
    0 < biasMass b ν ξ j a := by
  let m := Fintype.card (A j)
  have hm : 0 < m := Nat.zero_lt_of_lt (enum j a).isLt
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hj : m ≤ mStar (A := A) := Finset.le_sup (f := fun j => Fintype.card (A j)) (Finset.mem_univ j)
  have hjr : (m : ℝ) ≤ mStar (A := A) := by exact_mod_cast hj
  have hcoordinate (c : Coord A) : ν * |W ξ c| ≤ b / (4 * m) := calc
    _ ≤ ν * ‖W ξ‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (W ξ) c) hν
    _ ≤ b / (4 * mStar (A := A)) := hξ
    _ ≤ _ := div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)
  have hpert (c : Coord A) : |(1-b) * ν / b * W ξ c| ≤ 1 / (4 * m) := calc
    _ = ((1-b)/b) * (ν * |W ξ c|) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hb') hν) hb.le)]
      ring
    _ ≤ (1/b) * (b / (4*m)) := by
      apply mul_le_mul _ (hcoordinate c) (mul_nonneg hν (abs_nonneg _)) (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) hb.le
    _ = _ := by field_simp
  have hbound (k : ℕ) (hk : k ≤ m) : |biasBoundary b ν ξ j k - (k : ℝ) / m| ≤ 1 / (4*m) := by
    by_cases h0 : k = 0
    · simp [h0,biasBoundary]
    by_cases ht : k = m
    · rw [ht, biasBoundary_last _ _ _ _ hm, div_self hmr.ne', sub_self, abs_zero]; positivity
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hu : u < Fintype.card (A j) - 1 := by change u < m - 1; omega
    simpa [biasBoundary,hu,bias,m] using hpert ⟨j,⟨u,hu⟩⟩
  let k := (enum j a).val
  have hk : k < m := (enum j a).isLt
  have hleft := (abs_le.mp (hbound k hk.le)).2
  have hright := (abs_le.mp (hbound (k+1) hk)).1
  change 0 < biasBoundary b ν ξ j (k+1) - biasBoundary b ν ξ j k
  push_cast at hright
  have hgap : (2 : ℝ) * (1 / (4*m)) < 1 / m := by field_simp; linarith
  linarith [show ((k : ℝ) + 1) / m = (k : ℝ) / m + 1/m by ring]

theorem smallNoise_bias (b ν : ℝ) (hb : 0 < b) (hb' : b ≤ 1) (hν : 0 ≤ ν)
    (ξ : Fin N → Coord A → Fin J) (hξ : small b ν ξ) (j : I) (hm : 0 < Fintype.card (A j)) :
    let β := biasMass b ν ξ j
    IsProbability β ∧ (∀ a, 0 < β a) ∧
    (∀ l, cum j β l = bias b ν ξ j l) ∧
    ∀ μ : A j → ℝ, IsProbability μ →
      (∀ l, cum j μ l = bias b ν ξ j l) → μ = β := by
  let pos := bias_positive b ν hb hb' hν ξ hξ j
  have hβ : IsProbability (biasMass b ν ξ j) := ⟨fun a => (pos a).le, bias_total b ν ξ j hm⟩
  refine ⟨hβ,pos,bias_cum_cut b ν ξ j,?_⟩
  intro μ hμ heq
  exact cum_injective j hμ hβ (fun l => (heq l).trans (bias_cum_cut b ν ξ j l).symm)

theorem smallNoiseStatement_proved (b : ℝ) : SmallNoiseStatement (A := A) b := by
  intro hA hb hb' N J hN hJ
  refine ⟨largeProbability_le hA b hb N J hN hJ, ?_⟩
  intro ξ hξ j
  exact smallNoise_bias b (nu (A := A) b) hb (by linarith) (by unfold nu; positivity)
    ξ hξ j (by have := hA j; omega)

end KM.V3.Geometry
