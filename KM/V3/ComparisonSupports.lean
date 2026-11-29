import KM.V3.ComparisonComponent
import KM.V3.Commitment

noncomputable section
open scoped BigOperators
open Classical
namespace KM.V3.Prior.Data
open Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

private theorem pi1_no_added (t : D.Profile) (i : I) (h : ∀ x : D.Small, D.lambda x i (t i) = 0) :
    D.pi1 t = 0 := by
  unfold pi1
  apply Finset.sum_eq_zero
  intro x _
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (h x), mul_zero]

private theorem pi4_no_added (t : D.Profile) (i : I)
    (ho : ∀ o, t i ≠ D.orig i o) (hc : ∀ a, t i ≠ D.commit i a) : D.pi4 t = 0 := by
  unfold pi4
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro o _
  apply Finset.sum_eq_zero
  intro c _
  rw [if_neg]
  rintro ⟨ht,hrest⟩
  by_cases h : i = k
  · subst k; exact ho o ht
  · exact hc _ (hrest ⟨i,h⟩)

theorem pi_at_compare (t : D.Profile) (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J) (l : Cut A j)
    (ht : t i = D.compare i x j hj r l) : D.pi t = D.pi3 t := by
  have h₁ : D.pi1 t = 0 := D.pi1_no_added t i (fun y => by simp [ht,lambda,compare])
  have h₂ : D.pi2 t = 0 := by
    apply if_neg
    rintro ⟨y,k,o,_,ho,hrest⟩
    by_cases h : i = k
    · subst k; simp [ht,compare,orig] at ho
    · obtain ⟨s,he⟩ := hrest ⟨i,h⟩
      simp [ht,compare,threshold] at he
  have h₄ : D.pi4 t = 0 := D.pi4_no_added t i (by simp [ht,compare,orig]) (by simp [ht,compare,commit])
  simp [pi,h₁,h₂,h₄]

theorem pi_at_threshold (t : D.Profile) (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J)
    (ht : t j = D.threshold j x i hj.symm r) : D.pi t = D.pi2 t + D.pi3 t := by
  have h₁ : D.pi1 t = 0 := D.pi1_no_added t j (fun y => by simp [ht,lambda,threshold])
  have h₄ : D.pi4 t = 0 := D.pi4_no_added t j (by simp [ht,threshold,orig]) (by simp [ht,threshold,commit])
  simp [pi,h₁,h₄]

private def isCompare (i : I) (t : D.Ty i) : Prop := ∃ c : D.Cmp i, t = .inr (.inr (.inr c))

private theorem comparisonProfile_isCompare (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J) (l : Cut A j)
    (tj : D.Ty j) (h : ¬ D.isCompare j tj) (k : I) :
    D.isCompare k (D.comparisonProfile i j hj x r l tj k) ↔ k = i := by
  by_cases hi : k = i
  · subst k; simp [comparisonProfile,isCompare,compare]
  by_cases hj' : k = j
  · subst k; simpa [comparisonProfile,Function.update_of_ne hj, hj] using h
  · simp [comparisonProfile,Function.update_of_ne hj',isCompare,commit,hi]

private theorem comparisonSupport_repr (t : D.Profile) (ht : D.comparisonSupport t) :
    ∃ (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J) (l : Cut A j) (tj : D.Ty j),
      ((∃ o, D.consistent x.val o ∧ tj = D.orig j o) ∨ tj = D.threshold j x i hj.symm r) ∧
      t = D.comparisonProfile i j hj x r l tj := by
  rcases ht with ⟨i,j,hj,x,r,l,hi,hj',hrest⟩
  refine ⟨i,j,hj,x,r,l,t j,hj',?_⟩
  funext k
  by_cases he : k = i
  · subst k; simpa [comparisonProfile] using hi
  by_cases he' : k = j
  · subst k; simp [comparisonProfile,Function.update_of_ne hj]
  · simpa [comparisonProfile, Function.update_of_ne he, Function.update_of_ne he'] using hrest k he he'

private theorem compare_inj {i j j' : I} {hj : j ≠ i} {hj' : j' ≠ i}
    {x y : D.Large} {r r' : Fin D.J} {l : Cut A j} {l' : Cut A j'}
    (h : D.compare i x j hj r l = D.compare i y j' hj' r' l') :
    j = j' ∧ x = y ∧ r = r' ∧ HEq l l' := by
  have h' : (⟨⟨j,hj⟩,x,r,l⟩ : D.Cmp i) = ⟨⟨j',hj'⟩,y,r',l'⟩ := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))
  have hjj : j = j' := congrArg (fun c : D.Cmp i => c.1.val) h'
  subst j'
  simpa using h'

theorem compare_support_cases (t : D.Profile) (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J)
    (l : Cut A j) (ht : t i = D.compare i x j hj r l) (hs : D.comparisonSupport t) :
    (∃ o, D.consistent x.val o ∧ t = D.comparisonProfile i j hj x r l (D.orig j o)) ∨
      t = D.comparisonProfile i j hj x r l (D.threshold j x i hj.symm r) := by
  obtain ⟨i',j',hj',y,r',l',tj,hjtype,rfl⟩ := D.comparisonSupport_repr t hs
  have hnc : ¬ D.isCompare j' tj := by
    rcases hjtype with ⟨o,_,rfl⟩ | rfl <;> simp [isCompare,orig,threshold]
  have hii : i = i' := (D.comparisonProfile_isCompare _ _ _ _ _ _ _ hnc i).mp (by
    rw [ht]; exact ⟨_,rfl⟩)
  subst i'
  simp only [comparisonProfile,Function.update_self] at ht
  obtain ⟨rfl,rfl,rfl,he⟩ := D.compare_inj ht
  have := eq_of_heq he
  subst l
  rcases hjtype with ⟨o,ho,rfl⟩ | rfl
  · exact Or.inl ⟨o,ho,rfl⟩
  · exact Or.inr rfl

theorem threshold_support_cases (t : D.Profile) (i j : I) (hj : j ≠ i) (x : D.Large) (r : Fin D.J)
    (ht : t j = D.threshold j x i hj.symm r) (hs : D.comparisonSupport t) :
    ∃ l : Cut A j, t = D.comparisonProfile i j hj x r l (D.threshold j x i hj.symm r) := by
  obtain ⟨i',j',hj',y,r',l',tj,hjtype,rfl⟩ := D.comparisonSupport_repr t hs
  have hn : j ≠ i' := by rintro rfl; simp [comparisonProfile,threshold,compare] at ht
  have hsame : j = j' := by
    by_contra hn'
    simp [comparisonProfile,Function.update_of_ne hn,Function.update_of_ne hn',commit,threshold] at ht
  subst j'
  simp only [comparisonProfile,Function.update_of_ne hn,Function.update_self] at ht
  subst tj
  rcases hjtype with ⟨o,_,h⟩ | hh
  · simp [threshold,orig] at h
  · have he : x = y ∧ i = i' ∧ r = r' := by simpa [threshold] using hh
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact ⟨l',rfl⟩

theorem large_at_threshold_no_comparison (t : D.Profile) (j i : I) (hji : j ≠ i) (x : D.Large) (r : Fin D.J)
    (ht : t j = D.threshold j x i hji.symm r) (hlarge : D.largeSupport t) :
    ∀ l, t i ≠ D.compare i x j hji r l := by
  intro l he
  obtain ⟨y,k,o,_,htk,hrest⟩ := hlarge
  by_cases hik : i = k
  · subst k; simp [he,compare,orig] at htk
  · obtain ⟨s,hs⟩ := hrest ⟨i,hik⟩
    simp [he,compare,threshold] at hs

end KM.V3.Prior.Data
