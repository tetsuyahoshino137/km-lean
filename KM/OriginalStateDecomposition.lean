import KM.TotalVariation
import KM.RealizationMassAccounting

/-! Actual full-state outcome and normality for a finite elaboration that
retains a given original prior. No equilibrium selection is used. -/
noncomputable section
set_option maxHeartbeats 200000
namespace KM.OriginalStateDecomposition
open scoped BigOperators
local instance originalDecidableEq (U : Type*) : DecidableEq U := Classical.decEq U
local instance originalDecidable (P : Prop) : Decidable P := Classical.propDecidable P

theorem sum_range_injective {O S : Type*} [Fintype O] [Fintype S]
    (f : O → S) (hf : Function.Injective f) (F : S → ℝ) :
    (∑ s, if s ∈ Set.range f then F s else 0) = ∑ o, F (f o) := by
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun s => s ∈ Set.range f) = Finset.univ.image f := by
    ext s
    simp
  rw [he,Finset.sum_image (fun a _ b _ h => hf h)]

theorem sum_partition {O S : Type*} [Fintype O] [Fintype S]
    (f : O → S) (hf : Function.Injective f) (F : S → ℝ) :
    (∑ s, F s) = (∑ o, F (f o)) + ∑ s, if s ∉ Set.range f then F s else 0 := by
  rw [← sum_range_injective f hf F,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ∈ Set.range f <;> simp [hs]

theorem finite_residual_weight_mass {O S : Type} [Fintype O] [Fintype S]
    (q : DiscreteProb S) (p : DiscreteProb O) (f : O → S) (hf : Function.Injective f)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hp : ∀ t, q (f t) = p t/(1+Λ)) :
    (∑ t, if t ∉ Set.range f then (1+Λ)*q t else 0) = Λ := by
  have hpart := sum_partition f hf q.mass
  have hw : 1+Λ ≠ 0 := ne_of_gt (by linarith)
  have ho : (∑ t, q (f t)) = 1/(1+Λ) := by
    simp only [hp,← Finset.sum_div,p.finite_total]
  rw [q.finite_total,ho] at hpart
  have hr : (∑ t, if t ∉ Set.range f then (1+Λ)*q t else 0) =
      (1+Λ)*(∑ t, if t ∉ Set.range f then q t else 0) := by
    simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [hr]
  have hrest : (∑ t, if t ∉ Set.range f then q t else 0) = 1-1/(1+Λ) := by
    have hexact := congrArg (fun r : ℝ => r-1/(1+Λ)) hpart.symm
    simpa only [add_sub_cancel_left] using hexact
  rw [hrest]
  field_simp
  ring

/-- A generic finite event estimate keeps the logical predicate opaque. -/
theorem finite_original_event_mass_ge {O S : Type} [Fintype O] [Fintype S]
    (q : DiscreteProb S) (p : DiscreteProb O) (f : O → S) (hf : Function.Injective f)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hp : ∀ t, q (f t) = p t/(1+Λ))
    (G : Set O) (R : Set S) (h : ∀ t, t ∈ G → f t ∈ R) :
    p.eventMass G/(1+Λ) ≤ q.eventMass R := by
  let F : S → ℝ := fun t => if t ∈ R then q t else 0
  have hF : ∀ t, 0 ≤ F t := fun t => ite_nonneg (q.nonneg t) (le_refl 0)
  have hpart := sum_partition f hf F
  have ho : p.eventMass G/(1+Λ) ≤ ∑ t, F (f t) := by
    unfold DiscreteProb.eventMass
    rw [tsum_fintype,Finset.sum_div]
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : t ∈ G
    · simp only [if_pos ht,F,if_pos (h t ht),hp]
      exact le_rfl
    · simp only [if_neg ht,zero_div]
      exact hF _
  have hr : 0 ≤ ∑ t, if t ∉ Set.range f then F t else 0 :=
    Finset.sum_nonneg (fun t _ => ite_nonneg (hF t) (le_refl 0))
  have hevent : q.eventMass R = ∑ t, F t := by
    simp only [DiscreteProb.eventMass,tsum_fintype,F]
  rw [hevent]
  exact ho.trans ((le_add_of_nonneg_right hr).trans_eq hpart.symm)

variable {I : Type} [Fintype I] {A O : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
  (ι : ∀ i, O i → E.Types i)

def originalState (t : ∀ i, O i) : E.State := fun i => ι i (t i)

theorem originalState_injective (hι : ∀ i, Function.Injective (ι i)) :
    Function.Injective (originalState E ι) := by
  intro t u h
  funext i
  exact hι i (congrFun h i)

def originalLaw (p : DiscreteProb (∀ i, O i)) (σ : E.Strategy) : ActionProfile I A → ℝ :=
  actionMeasure p.mass (fun t a => ∏ i, σ i (ι i (t i)) (a i))

theorem originalLaw_probability (p : DiscreteProb (∀ i, O i)) (σ : E.Strategy) :
    IsProbability (originalLaw E ι p σ) := by
  apply actionMeasure_isProbability ⟨p.nonneg,p.finite_total⟩
  intro t
  exact ⟨(independentAction I A (fun i => σ i (ι i (t i)))).nonneg,
    (independentAction I A (fun i => σ i (ι i (t i)))).finite_total⟩

/-- A raw measure on all additional states, including every helper state. -/
def residualWeight (Λ : ℝ) (t : E.State) : ℝ :=
  if t ∉ Set.range (originalState E ι) then (1+Λ)*E.prior t else 0

def residualOutcome (Λ : ℝ) (σ : E.Strategy) : ActionProfile I A → ℝ :=
  actionMeasure (residualWeight E ι Λ) (fun t a => ∏ i, σ i (t i) (a i))

theorem residualWeight_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : E.State) :
    0 ≤ residualWeight E ι Λ t := by
  unfold residualWeight
  exact ite_nonneg (mul_nonneg (by linarith) (E.prior.nonneg t)) (le_refl 0)

theorem residualOutcome_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (σ : E.Strategy) :
    ∀ a, 0 ≤ residualOutcome E ι Λ σ a := by
  apply actionMeasure_nonneg (residualWeight_nonneg E ι hΛ)
  intro t
  exact ⟨(independentAction I A (fun i => σ i (t i))).nonneg,
    (independentAction I A (fun i => σ i (t i))).finite_total⟩

variable (hι : ∀ i, Function.Injective (ι i))
  (p : DiscreteProb (∀ i, O i)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
  (hprior : ∀ t, E.prior (originalState E ι t) = p t/(1+Λ))

include hι hΛ hprior

theorem residualWeight_mass : (∑ t, residualWeight E ι Λ t) = Λ := by
  unfold residualWeight
  have h := finite_residual_weight_mass E.prior p (originalState E ι)
    (originalState_injective E ι hι) hΛ hprior
  refine Eq.trans ?_ h
  apply Finset.sum_congr (by ext; simp)
  intro t _
  by_cases ht : t ∈ Set.range (originalState E ι) <;> simp [ht]

theorem residualOutcome_mass (σ : E.Strategy) :
    (∑ a, residualOutcome E ι Λ σ a) = Λ := by
  rw [residualOutcome,actionMeasure_mass]
  · exact residualWeight_mass E ι hι p hΛ hprior
  · intro t
    exact ⟨(independentAction I A (fun i => σ i (t i))).nonneg,
      (independentAction I A (fun i => σ i (t i))).finite_total⟩

theorem full_outcome_decomposition (σ : E.Strategy) :
    E.outcomeMass σ = addedOutcome (originalLaw E ι p σ) (residualOutcome E ι Λ σ) Λ := by
  funext a
  have hw : 1+Λ ≠ 0 := ne_of_gt (by linarith)
  have hpart := sum_partition (originalState E ι) (originalState_injective E ι hι)
    (fun t => E.prior t * ∏ i, σ i (t i) (a i))
  have ho : (∑ t, E.prior (originalState E ι t)*∏ i, σ i (originalState E ι t i) (a i)) =
      originalLaw E ι p σ a/(1+Λ) := by
    simp only [hprior,originalState,originalLaw,actionMeasure,div_mul_eq_mul_div,← Finset.sum_div]
  have hr : residualOutcome E ι Λ σ a = (1+Λ)*
      (∑ t, if t ∉ Set.range (originalState E ι) then E.prior t*∏ i, σ i (t i) (a i) else 0) := by
    simp only [residualOutcome,actionMeasure,residualWeight,ite_mul,zero_mul,
      Finset.mul_sum,mul_ite,mul_zero,mul_assoc]
  rw [ho] at hpart
  change (∑' t, E.prior t*∏ i, σ i (t i) (a i)) = _
  rw [tsum_fintype,hpart]
  unfold addedOutcome
  rw [hr]
  field_simp

theorem full_outcome_tv_le (σ : E.Strategy) :
    tv (E.outcomeMass σ) (originalLaw E ι p σ) ≤ Λ/(1+Λ) := by
  rw [full_outcome_decomposition E ι hι p hΛ hprior]
  exact addedOutcome_tv_le (originalLaw_probability E ι p σ)
    (residualOutcome_nonneg E ι hΛ σ) (residualOutcome_mass E ι hι p hΛ hprior σ) hΛ

/-- Every good original type must be normal on every positive-probability
state, not just on the retained original states. -/
theorem normality_mass_ge (g : BaseGame I A) (S : ∀ i, Set (O i))
    (hnormal : ∀ i t, t ∈ S i → E.IsNormal g i (ι i t)) :
    p.eventMass (RealizationMassAccounting.allGood S)/(1+Λ) ≤
      E.prior.eventMass {t | ∀ i, E.IsNormal g i (t i)} := by
  exact finite_original_event_mass_ge E.prior p (originalState E ι)
    (originalState_injective E ι hι) hΛ hprior
    (RealizationMassAccounting.allGood S) {t | ∀ i, E.IsNormal g i (t i)}
    (fun t ht i => hnormal i (t i) (ht i))

#print axioms full_outcome_decomposition
#print axioms full_outcome_tv_le
#print axioms normality_mass_ge
end KM.OriginalStateDecomposition
