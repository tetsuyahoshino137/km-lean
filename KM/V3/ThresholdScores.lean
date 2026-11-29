import KM.V3.AddedPayoff

noncomputable section
open scoped BigOperators
open Classical
namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

def thrComparisonProfile (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J) (l : Cut A j) : D.Profile :=
  D.comparisonProfile i j hj x r l (D.threshold j x i hj.symm r)

private theorem thrProfile_inj (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J) :
    Function.Injective (D.thrComparisonProfile i j hj x r) := by
  intro l l' h
  simpa [thrComparisonProfile,comparisonProfile,compare] using congrFun h i

theorem threshold_numerator_sum (σ : D.Strategy) (i j : I) (hj : j ≠ i) (x : D.Large)
    (r : Fin D.J) (a : A j) :
    D.numerator D.pi σ j (D.threshold j x i hj.symm r) a =
      D.kappa * ∑ l : Cut A j, D.pureAt σ j a (D.thrComparisonProfile i j hj x r l) := by
  rw [D.numerator_eq,Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective _ (D.thrProfile_inj i j hj x r)
  · intro t hout
    split_ifs with ht
    · by_cases hc : ∃ l : Cut A j, t i = D.compare i x j hj r l
      · obtain ⟨l,hl⟩ := hc
        rw [D.pi_at_compare t i j hj x r l hl]
        have hns : ¬ D.comparisonSupport t := by
          intro hs
          obtain ⟨l',h'⟩ := D.threshold_support_cases t i j hj x r ht hs
          exact hout ⟨l',h'.symm⟩
        simp [pi3,hns]
      · exact mul_eq_zero_of_right _ (D.pureAt_const σ j a t 0 (fun c => by
          simp [payoff,ht,threshold,thresholdPayoff,hc]))
    · rfl
  · intro l
    let t := D.thrComparisonProfile i j hj x r l
    have ht : t j = D.threshold j x i hj.symm r := by simp [t,thrComparisonProfile,comparisonProfile,Function.update_of_ne hj]
    have hi : t i = D.compare i x j hj r l := by simp [t,thrComparisonProfile,comparisonProfile]
    have hs : D.comparisonSupport t := D.comparisonSupport_profile i j hj x r l _ (Or.inr rfl)
    rw [if_pos ht,D.pi_at_compare _ _ _ _ _ _ _ hi,pi3,if_pos hs]

theorem phi_score_at_comparison (σ : D.Strategy) (i j : I) (hj : j ≠ i) (x : D.Large)
    (r : Fin D.J) (l : Cut A j) (a : A j) :
    let m := Fintype.card (A j)
    D.pureAt σ j a (D.thrComparisonProfile i j hj x r l) =
      if (Geometry.enum j a).val = l.val then
        ((m : ℝ) - ((l.val : ℝ) + 1)) / m * σ i (D.compare i x j hj r l) (D.designatedOne i)
      else if (Geometry.enum j a).val + 1 = m then 1 / (2*(m:ℝ)*(m-1:ℝ)) else 0 := by
  let t := D.thrComparisonProfile i j hj x r l
  set m := Fintype.card (A j) with hmdef
  set k := (enum j a).val with hkdef
  let f (a' : A i) : ℝ := if k = l.val then
    ((m:ℝ) - ((l.val:ℝ)+1)) / m * (if a' = D.designatedOne i then 1 else 0)
    else if k+1 = m then 1/(2*(m:ℝ)*(m-1:ℝ)) else 0
  have ht : t j = D.threshold j x i hj.symm r := by simp [t,thrComparisonProfile,comparisonProfile,Function.update_of_ne hj]
  have hi : t i = D.compare i x j hj r l := by simp [t,thrComparisonProfile,comparisonProfile]
  have hex : ∃ l' : Cut A j, t i = D.compare i x j hj r l' := ⟨l,hi⟩
  have hunique (l' : Cut A j) (hl' : t i = D.compare i x j hj r l') : l' = l := by
    have he : D.compare i x j hj r l' = D.compare i x j hj r l := hl'.symm.trans hi
    simpa only [compare,Sum.inr.injEq,Sigma.mk.inj_iff,heq_eq_eq,Prod.mk.injEq,
      true_and,and_self] using he
  have hp (c : Opp A j) : D.payoff j (Geometry.insert j a c) t = f (c ⟨i,hj.symm⟩) := by
    simp only [payoff,ht,threshold]
    unfold thresholdPayoff
    dsimp only
    split
    next h =>
      have heq : Classical.choose h = l := hunique _ (Classical.choose_spec h)
      rw [heq]
      simp [Geometry.insert, hj.symm, f, m, k]
    next hn => exact False.elim (hn hex)
  change D.pureAt σ j a t = _
  rw [D.pureAt_local σ j i hj.symm a t f hp, hi]
  by_cases h₁ : k = l.val
  · simp only [f, h₁,if_pos rfl, mul_assoc, ite_mul,one_mul,zero_mul,← Finset.mul_sum,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp [← hkdef, m, h₁]
  · by_cases h₂ : k+1 = m
    · simp [f, h₁, h₂, ← Finset.mul_sum, DiscreteProb.finite_total, ← hkdef, ← hmdef]
    · simp [f, h₁, h₂, ← hkdef, ← hmdef]

theorem threshold_numerator (σ : D.Strategy) (i j : I) (hj : j ≠ i) (x : D.Large)
    (r : Fin D.J) (a : A j) :
    let m := Fintype.card (A j)
    let k := (Geometry.enum j a).val
    D.numerator D.pi σ j (D.threshold j x i hj.symm r) a =
      D.kappa / m * (if h : k < m-1 then ((m : ℝ) - ((k : ℝ)+1)) *
        σ i (D.compare i x j hj r ⟨k,h⟩) (D.designatedOne i) else 1/2) := by
  set m := Fintype.card (A j) with hmdef
  set k := (enum j a).val with hkdef
  have hm : 2 ≤ m := D.hA j
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsub : 0 < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  rw [D.threshold_numerator_sum σ i j hj x r a]
  simp only [D.phi_score_at_comparison σ i j hj x r, ← hkdef, ← hmdef]
  change _ = D.kappa / (m : ℝ) * (if h : k < m-1 then _ else 1/2)
  by_cases hk : k < m-1
  · let l : Cut A j := ⟨k,hk⟩
    rw [dif_pos hk, Finset.sum_eq_single l]
    · simp [l]
      ring
    · intro l' _ hne
      have hneq : k ≠ l'.val := fun he => hne (Fin.ext he.symm)
      simp [hneq,show k+1 ≠ m by omega]
    · simp
  · have he : k+1 = m := by have : k < m := (enum j a).isLt; omega
    rw [dif_neg hk]
    have hnot (l : Cut A j) : k ≠ l.val := by have := l.isLt; change l.val < m-1 at this; omega
    simp [← hmdef,hnot,he,Cut, Fintype.card_fin]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    field_simp

end KM.V3.Prior.Data
