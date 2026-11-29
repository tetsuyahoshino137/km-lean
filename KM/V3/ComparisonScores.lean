import KM.V3.AddedPayoff
import KM.V3.RuleAverages

noncomputable section
open scoped BigOperators
open Classical
namespace KM.V3.Prior.Data
open Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

def cmpOriginalProfile (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J) (l : Cut A j)
    (p : Fin D.N × Fin D.J) : D.Profile :=
  D.comparisonProfile i j hj x r l (D.orig j (D.originalAt x.val p.1 p.2))

private theorem cmpOriginal_inj (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J) (l : Cut A j) :
    Function.Injective (D.cmpOriginalProfile i j hj x r l) := by
  intro p p' he
  have ha := congrFun he j
  simp only [cmpOriginalProfile,comparisonProfile,Function.update_of_ne hj,Function.update_self,
    orig,Sum.inl.injEq] at ha
  exact Prod.ext (congrArg Sigma.fst ha) (congrArg (fun o : D.Original => o.2.2) ha)

theorem compare_numerator_sum (σ : D.Strategy) (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J)
    (l : Cut A j) (a : A i) :
    D.numerator D.pi σ i (D.compare i x j hj r l) a =
      D.kappa * ∑ p : Fin D.N × Fin D.J, D.pureAt σ i a (D.cmpOriginalProfile i j hj x r l p) := by
  rw [D.numerator_eq,Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective _ (D.cmpOriginal_inj i j hj x r l)
  · intro t hout
    split_ifs with ht
    · rw [D.pi_at_compare t i j hj x r l ht]
      by_cases hs : D.comparisonSupport t
      · rcases D.compare_support_cases t i j hj x r l ht hs with ⟨o,ho,he⟩ | he
        · exfalso
          apply hout
          refine ⟨(o.1,o.2.2),?_⟩
          rw [he,cmpOriginalProfile]
          congr 2
          rcases o with ⟨k,ξ,s⟩
          change Comparison.prefix _ x.val = ξ at ho
          simp [originalAt,ho]
        · rw [he]
          let t' := D.comparisonProfile i j hj x r l (D.threshold j x i hj.symm r)
          have hi : t' i = D.compare i x j hj r l := by simp [t',comparisonProfile]
          have hj' : t' j = D.threshold j x i hj.symm r := by simp [t',comparisonProfile,Function.update_of_ne hj]
          have hz : D.pureAt σ i a t' = 0 := D.pureAt_const σ i a t' 0 (fun c => by
            simp [payoff,hi,compare,comparisonPayoff,hj',threshold,orig])
          exact mul_eq_zero_of_right _ hz
      · simp [pi3,hs]
    · rfl
  · intro p
    let t := D.cmpOriginalProfile i j hj x r l p
    have ht : t i = D.compare i x j hj r l := by simp [t,cmpOriginalProfile,comparisonProfile]
    have hs : D.comparisonSupport t := D.comparisonSupport_profile i j hj x r l (D.orig j (D.originalAt x.val p.1 p.2)) (Or.inl ⟨D.originalAt x.val p.1 p.2,rfl,rfl⟩)
    rw [if_pos ht,D.pi_at_compare _ _ _ _ _ _ _ ht,pi3,if_pos hs]

theorem compare_numerator (σ : D.Strategy) (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J)
    (l : Cut A j) (a : A i) :
    D.numerator D.pi σ i (D.compare i x j hj r l) a =
      D.kappa * ((D.N : ℝ) * D.J) *
      (if a = D.designatedOne i then (theta D.b (D.X σ x.val) j l - signal r) /
        (2 - D.b + |D.chi x.val j r l|) else if a = D.designatedZero i then 0 else -1) := by
  rw [D.compare_numerator_sum]
  simp only [cmpOriginalProfile, D.pureAt_compare_original]
  let μ (p : Fin D.N × Fin D.J) := σ j (D.orig j (D.originalAt x.val p.1 p.2))
  have hsum : ∑ p : Fin D.N × Fin D.J, cum j (μ p) l =
      ((D.N : ℝ) * D.J) * D.Z σ x.val ⟨j,l⟩ := by
    dsimp [Z,rule,μ,originalAt]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div]
    have hN : (D.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.N_pos.ne'
    have hJ : (D.J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.J_pos.ne'
    field_simp
  by_cases h1 : a = D.designatedOne i
  · simp only [if_pos h1]
    rw [D.chiIdentityStatement_proved x j σ r l]
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    simp [Fintype.card_prod]
    ring
  · by_cases h0 : a = D.designatedZero i
    · simp only [if_neg h1,if_pos h0,Finset.sum_const_zero,mul_zero]
    · simp [h1,h0,Fintype.card_prod]

end KM.V3.Prior.Data
