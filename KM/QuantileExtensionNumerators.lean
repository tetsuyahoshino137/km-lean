import KM.QuantileExtensionExpectations
import KM.NormalExtensionNumerators
import KM.FiniteIndicatorSums

noncomputable section
namespace KM.QuantileExtension
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
local instance quantileNumeratorIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileNumeratorPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (R C : I) (recipient : E.Types R) {Θ K : ℕ} (source : Fin K → E.Types C)
  (S : (i : I) → Set (E.Types i)) (g : BaseGame I A)
  (Rhigh Rlow : A R) (Chigh : A C) (fillerAction : ∀ i, A i)
  (profiles : Fin (K+1) → (h : Opponent R) → A h.val) (r v : ℝ)
  (hr : 0 < r) (hv : 0 < v) (hΘ : 0 < Θ)


def normalizer (R : I) (Θ K : ℕ) (r v : ℝ) : ℝ :=
  FiniteExtension.normalizer (weight R (Θ := Θ) (K := K) r v)

include hr hv hΘ in
theorem normalizer_pos : 0 < normalizer R Θ K r v :=
  FiniteExtension.normalizer_pos _ (weight_pos R hr hv hΘ)

include Θ K in
theorem fresh_numerator (hRC : R ≠ C) (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (i : I) (h : FreshTypes E R C recipient (Θ := Θ) source i) (a : A i) :
    (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).expectedPayoffNumerator σ i (.inr h) a =
      (∑ x, if observation E R C recipient source x i=.inr h then
        weight R r v x * expectation E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ i a x else 0)/normalizer R Θ K r v := by
  have he := FiniteExtension.fresh_numerator E (observation E R C recipient source) S g
    (helperPayoff R C Rhigh Rlow Chigh fillerAction profiles r)
    (TrimFreshTypes.reachable E (rawObserve E R C recipient source))
    (weight R r v) (weight_pos R hr hv hΘ)
    (TrimFreshTypes.observe_injective _ _ (rawObserve_injective E R C recipient source hRC))
    (TrimFreshTypes.fresh_at_each_atom _ _ (fresh_at_each_atom E R C recipient source hRC)) σ i h a
  convert he using 1

theorem fresh_numerator_type (hRC : R ≠ C) (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (i : I) (ti : E.Types i ⊕ FreshTypes E R C recipient (Θ := Θ) source i)
    (hti : ∃ h, ti=Sum.inr h) (a : A i) :
    (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).expectedPayoffNumerator σ i ti a =
      (∑ x, if observation E R C recipient source x i=ti then
        weight R r v x * expectation E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ i a x else 0)/normalizer R Θ K r v := by
  obtain ⟨h,rfl⟩ := hti
  exact fresh_numerator E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC σ i h a

/-- Every flag's full numerator comes only from its own active comparison atom. -/
theorem flag_numerator (hRC : R ≠ C) (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (m : Fin Θ) (l : Fin K) (a : A R) :
    (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).expectedPayoffNumerator σ R (flagType E R C recipient source m l) a =
      if a=Rhigh then (σ C (.inl (source l)) Chigh-OutputLabels.midpoint Θ m.val)/normalizer R Θ K r v
      else if a=Rlow then 0 else -r/normalizer R Θ K r v := by
  rw [fresh_numerator_type E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC σ R (flagType E R C recipient source m l) ⟨_,rfl⟩ a]
  simp_rw [flag_occurrence]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hpass := expectation_flag_passive E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ
  simp only [scoreState] at hpass
  simp_rw [hpass]
  simp only [mul_zero, ite_self, ↓reduceIte, Finset.sum_const_zero, add_zero]
  simp only [ite_to_classical]
  rw [sum_select_pair m l (fun n k => weight R r v (.inl (n,k)) * expectation E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ R a (.inl (n,k))) (d := fun n k => Classical.propDecidable (n=m ∧ k=l))]
  have hflag := expectation_flag E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC σ m l a
  simp only [flagState] at hflag
  rw [hflag]
  simp only [weight]
  by_cases hh : a=Rhigh
  · simp only [if_pos hh]
    field_simp
  · by_cases hl : a=Rlow
    · simp only [if_neg hh, if_pos hl, mul_zero, zero_div]
    · simp only [if_neg hh, if_neg hl, mul_neg, mul_one]

def finalScore (D : Fin K → ℝ) (h : Opponent R) (a : A h.val) : ℝ :=
  (if a=profiles (Fin.last K) h then 1 else 0) +
    ∑ l, D l*((if a=profiles l.castSucc h then 1 else 0)-(if a=profiles l.succ h then 1 else 0))

/-- All final actions compare the paper's exact common-flag telescoping score. -/
theorem final_numerator (hRC : R ≠ C) (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (m : Fin Θ) (h : Opponent R) (a : A h.val) :
    (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).expectedPayoffNumerator σ h.val (finalType E R C recipient source m h) a =
      finalScore R profiles (fun l => σ R (flagType E R C recipient source m l) Rhigh) h a/normalizer R Θ K r v := by
  rw [fresh_numerator_type E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC σ h.val (finalType E R C recipient source m h) ⟨_,rfl⟩ a]
  simp_rw [final_occurrence]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [↓reduceIte, Finset.sum_const_zero, zero_add]
  have hout := expectation_output E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ
  simp only [outputState] at hout
  simp_rw [hout]
  simp only [mul_zero, ite_self, Finset.sum_const_zero, add_zero]
  simp only [ite_to_classical]
  rw [sum_select_outer_inner m h (fun n l j => weight R r v (.inr (.inl (n,l,j))) * expectation E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ h.val a (.inr (.inl (n,l,j)))) (d := fun n j => Classical.propDecidable (n=m ∧ j=h)),
    sum_select_pair m h (fun n j => weight R r v (.inr (.inr (.inl (n,j)))) * expectation E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ h.val a (.inr (.inr (.inl (n,j))))) (d := fun n j => Classical.propDecidable (n=m ∧ j=h))]
  have hscore := expectation_score E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ
  have hconstant := expectation_constant E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ
  simp only [scoreState] at hscore
  simp only [constantState] at hconstant
  simp_rw [hscore, hconstant]
  simp only [weight]
  have hc (z : ℝ) : r*(z/r)=z := by field_simp [ne_of_gt hr]
  simp_rw [hc]
  unfold finalScore
  ring

#print axioms flag_numerator
#print axioms final_numerator
end KM.QuantileExtension
