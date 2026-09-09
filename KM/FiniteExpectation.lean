import KM.Model

/-!
# Finite vector expectations under the actual discrete probability model

Every expectation is a finite sum using `DiscreteProb.mass`. No integrability
or interchange axiom is introduced. The conditional distribution is constructed
from an event of proved positive mass.
-/

noncomputable section
namespace KM.DiscreteProb
open scoped BigOperators

variable {Ω : Type} [Fintype Ω]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual finite vector expectation; completeness is unnecessary. -/
def mean (p : DiscreteProb Ω) (f : Ω → E) : E := ∑ ω, p ω • f ω

/-- Useful when reindexing or changing the finite enumeration instance. -/
theorem mean_eq_tsum (p : DiscreteProb Ω) (f : Ω → E) :
    p.mean f = ∑' ω, p ω • f ω := (tsum_fintype _).symm

theorem mean_const (p : DiscreteProb Ω) (c : E) : p.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_smul, p.finite_total, one_smul]

theorem mean_zero (p : DiscreteProb Ω) : p.mean (fun _ => (0 : E)) = 0 := mean_const p 0

theorem mean_add (p : DiscreteProb Ω) (f g : Ω → E) :
    p.mean (fun ω => f ω + g ω) = p.mean f + p.mean g := by
  simp only [mean, smul_add, Finset.sum_add_distrib]

theorem mean_sub (p : DiscreteProb Ω) (f g : Ω → E) :
    p.mean (fun ω => f ω - g ω) = p.mean f - p.mean g := by
  simp only [mean, smul_sub, Finset.sum_sub_distrib]

theorem mean_smul (p : DiscreteProb Ω) (c : ℝ) (f : Ω → E) :
    p.mean (fun ω => c • f ω) = c • p.mean f := by
  simp only [mean, Finset.smul_sum, smul_smul]
  congr 1
  funext ω
  rw [mul_comm]

theorem mean_smul_const (p : DiscreteProb Ω) (f : Ω → ℝ) (c : E) :
    p.mean (fun ω => f ω • c) = (p.mean f) • c := by
  simp only [mean, smul_smul, smul_eq_mul, Finset.sum_smul]

theorem mean_sum {J : Type*} [Fintype J] (p : DiscreteProb Ω) (f : J → Ω → E) :
    p.mean (fun ω => ∑ j, f j ω) = ∑ j, p.mean (f j) := by
  simp only [mean, Finset.smul_sum]
  exact Finset.sum_comm

/-- A continuous linear map commutes with actual finite expectation. -/
theorem mean_clm (p : DiscreteProb Ω) (D : E →L[ℝ] F) (f : Ω → E) :
    p.mean (fun ω => D (f ω)) = D (p.mean f) := by
  simp only [mean, map_sum, map_smul]

theorem mean_mono (p : DiscreteProb Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    p.mean f ≤ p.mean g :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (p.nonneg ω))

theorem mean_nonneg (p : DiscreteProb Ω) {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ p.mean f :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (p.nonneg ω) (h ω))

theorem norm_mean_le_mean_norm (p : DiscreteProb Ω) (f : Ω → E) :
    ‖p.mean f‖ ≤ p.mean (fun ω => ‖f ω‖) := by
  calc
    _ ≤ ∑ ω, ‖p ω • f ω‖ := norm_sum_le _ _
    _ = _ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.nonneg _), mean, smul_eq_mul]

theorem norm_mean_le (p : DiscreteProb Ω) (f : Ω → E) {C : ℝ}
    (h : ∀ ω, ‖f ω‖ ≤ C) : ‖p.mean f‖ ≤ C := by
  exact (norm_mean_le_mean_norm p f).trans ((p.mean_mono h).trans_eq (p.mean_const C))

theorem norm_mean_le_mean_bound (p : DiscreteProb Ω) (f : Ω → E) (g : Ω → ℝ)
    (h : ∀ ω, ‖f ω‖ ≤ g ω) : ‖p.mean f‖ ≤ p.mean g :=
  (norm_mean_le_mean_norm p f).trans (p.mean_mono h)

theorem mean_congr_support (p : DiscreteProb Ω) {f g : Ω → E}
    (h : ∀ ω, 0 < p ω → f ω = g ω) : p.mean f = p.mean g := by
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hp : 0 < p ω
  · rw [h ω hp]
  · have hpzero : p ω = 0 := le_antisymm (not_lt.mp hp) (p.nonneg ω)
    simp [hpzero]

local instance finiteExpectationPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Normalize the original masses on a positive-mass event. -/
def condition (p : DiscreteProb Ω) (s : Set Ω) (hs : 0 < p.eventMass s) : DiscreteProb Ω where
  mass ω := (if ω ∈ s then p ω else 0) / p.eventMass s
  nonneg ω := div_nonneg (by split_ifs <;> simp_all [p.nonneg]) hs.le
  summable_mass := (hasSum_fintype _).summable
  total := by
    rw [tsum_fintype, ← Finset.sum_div]
    have heq : (∑ ω, if ω ∈ s then p ω else 0) = p.eventMass s := by
      simp only [eventMass, tsum_fintype]
    rw [heq, div_self hs.ne']

theorem condition_mass_zero (p : DiscreteProb Ω) (s : Set Ω) (hs : 0 < p.eventMass s)
    {ω : Ω} (hω : ω ∉ s) : p.condition s hs ω = 0 := by
  simp only [condition, if_neg hω, zero_div]

theorem condition_mean (p : DiscreteProb Ω) (s : Set Ω) (hs : 0 < p.eventMass s)
    (f : Ω → E) :
    (p.condition s hs).mean f = (p.eventMass s)⁻¹ • ∑ ω, (if ω ∈ s then p ω else 0) • f ω := by
  simp only [mean, condition, Finset.smul_sum, smul_smul, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro ω _
  rw [mul_comm]

theorem condition_mean_real (p : DiscreteProb Ω) (s : Set Ω) (hs : 0 < p.eventMass s)
    (f : Ω → ℝ) :
    (p.condition s hs).mean f =
      (∑ ω, if ω ∈ s then p ω * f ω else 0) / p.eventMass s := by
  rw [condition_mean]
  simp only [smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp

theorem condition_mean_congr (p : DiscreteProb Ω) (s : Set Ω) (hs : 0 < p.eventMass s)
    {f g : Ω → E} (h : Set.EqOn f g s) :
    (p.condition s hs).mean f = (p.condition s hs).mean g := by
  apply mean_congr_support
  intro ω hω
  apply h
  by_contra hn
  rw [condition_mass_zero p s hs hn] at hω
  exact lt_irrefl _ hω

end KM.DiscreteProb
