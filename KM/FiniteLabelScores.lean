import KM.QuantileLabels

/-! Finite-index score interfaces for the actual common-label final types. -/
noncomputable section
namespace KM.OutputLabels
open scoped BigOperators
local instance finiteLabelPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def finiteLabelScore {K : ℕ} {B : Type} (c : Fin (K+1) → B) (D : Fin K → ℝ) (a : B) : ℝ :=
  (if a=c (Fin.last K) then 1 else 0)+
    ∑ l, D l*((if a=c l.castSucc then 1 else 0)-(if a=c l.succ then 1 else 0))

def sequence {K : ℕ} {B : Type} (c : Fin (K+1) → B) (n : ℕ) : B :=
  c ⟨min n K, Nat.lt_succ_of_le (min_le_right _ _)⟩
def flags {K : ℕ} (D : Fin K → ℝ) (n : ℕ) : ℝ := if h : n<K then D ⟨n,h⟩ else 0

theorem finiteLabelScore_eq {K : ℕ} {B : Type} (c : Fin (K+1) → B) (D : Fin K → ℝ) (a : B) :
    finiteLabelScore c D a=labelScore (sequence c) K (flags D) a := by
  classical
  unfold finiteLabelScore labelScore sequence
  rw [Finset.sum_range]
  simp only [min_self]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hl : l.val ≤ K := l.isLt.le
  have hls : l.val+1 ≤ K := l.isLt
  simp only [flags, dif_pos l.isLt, min_eq_left hl, min_eq_left hls]
  rfl

theorem clean_finite_score {K : ℕ} {B : Type} (c : Fin (K+1) → B)
    (p : Fin (K+1)) (D : Fin K → ℝ)
    (hD : ∀ l, D l=if p.val ≤ l.val then 1 else 0) (a : B) :
    finiteLabelScore c D a=if a=c p then 1 else 0 := by
  rw [finiteLabelScore_eq]
  have hp : p.val ≤ K := Nat.lt_succ_iff.mp p.isLt
  have he := clean_label_score (sequence c) K p.val hp (flags D) (by
    intro l hl
    simpa only [flags, dif_pos hl] using hD ⟨l,hl⟩) a
  simpa only [sequence, min_eq_left hp] using he

section Joint
variable {J : Type} [Fintype J] {B : J → Type} [∀ j, Fintype (B j)]

theorem clean_finite_joint_law {K : ℕ} (c : Fin (K+1) → ∀ j, B j)
    (p : Fin (K+1)) (D : Fin K → ℝ)
    (hD : ∀ l, D l=if p.val ≤ l.val then 1 else 0)
    (q : ∀ j, B j → ℝ) (hq : ∀ j, IsProbability (q j))
    (hBR : ∀ j a, 0 < q j a → ∀ b,
      finiteLabelScore (fun l => c l j) D b ≤ finiteLabelScore (fun l => c l j) D a)
    (a : ∀ j, B j) : jointLaw q a=if a=c p then 1 else 0 := by
  classical
  have hpure (j : J) (b : B j) : q j b=if b=c p j then 1 else 0 :=
    mixedBR_indicator_forces_pure (q j) (hq j) (c p j)
      (finiteLabelScore (fun l => c l j) D) (clean_finite_score _ p D hD) (hBR j) b
  by_cases ha : a=c p
  · subst a
    simp [jointLaw, hpure]
  · rw [if_neg ha]
    obtain ⟨j,hj⟩ : ∃ j, a j ≠ c p j := by
      by_contra! h
      exact ha (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hpure, hj]
end Joint

#print axioms clean_finite_joint_law
end KM.OutputLabels
