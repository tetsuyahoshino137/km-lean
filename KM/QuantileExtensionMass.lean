import KM.QuantileExtensionNumerators

set_option maxHeartbeats 800000
noncomputable section
namespace KM.QuantileExtension
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
local instance quantileMassIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileMassPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (R C : I) (recipient : E.Types R) {Θ K : ℕ} (source : Fin K → E.Types C)
  (S : (i : I) → Set (E.Types i)) (g : BaseGame I A)
  (Rhigh Rlow : A R) (Chigh : A C) (fillerAction : ∀ i, A i)
  (profiles : Fin (K+1) → (h : Opponent R) → A h.val) (r v : ℝ)
  (hr : 0 < r) (hv : 0 < v) (hΘ : 0 < Θ)


def auxiliaryCount (R : I) (Θ K : ℕ) : ℕ :=
  Θ*K + Θ*K*Fintype.card (Opponent R) + Θ*Fintype.card (Opponent R)

include hΘ in
theorem normalizer_eq : normalizer R Θ K r v = 1+(auxiliaryCount R Θ K : ℝ)*r+v := by
  unfold normalizer FiniteExtension.normalizer
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, weight, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, auxiliaryCount, Nat.cast_add, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hΘ)]
  ring

theorem old_prior (hRC : R ≠ C) (t : E.State) :
    (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).prior (fun i => Sum.inl (t i)) = E.prior t/normalizer R Θ K r v :=
  FiniteExtension.prior_at_atom _ _ _ _ _ _
    (TrimFreshTypes.observe_injective _ _ (rawObserve_injective E R C recipient source hRC))
    (TrimFreshTypes.fresh_at_each_atom _ _ (fresh_at_each_atom E R C recipient source hRC)) (.inl t)

theorem output_prior (hRC : R ≠ C) (m : Fin Θ) :
    (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).prior (observation E R C recipient source (outputState m)) =
      (v/Θ)/normalizer R Θ K r v :=
  FiniteExtension.prior_at_atom _ _ _ _ _ _
    (TrimFreshTypes.observe_injective _ _ (rawObserve_injective E R C recipient source hRC))
    (TrimFreshTypes.fresh_at_each_atom _ _ (fresh_at_each_atom E R C recipient source hRC)) (.inr (outputState m))

theorem output_mass (hRC : R ≠ C) :
    (∑ m : Fin Θ, (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).prior (observation E R C recipient source (outputState m))) =
      v/normalizer R Θ K r v := by
  simp_rw [output_prior E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hΘ)]

def outputLaw (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy) : E.OpponentAction R → ℝ :=
  OutputLabels.labelMixture (fun _ : Fin Θ => 1/(Θ : ℝ))
    (fun m (h : Opponent R) b => σ h.val (finalType E R C recipient source m h) b)

theorem outputLaw_probability (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy) : IsProbability (outputLaw E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ) := by
  have hw : IsProbability (fun _ : Fin Θ => 1/(Θ : ℝ)) := by
    constructor
    · intro m; positivity
    · simp [Nat.cast_ne_zero.mpr (ne_of_gt hΘ)]
  have hq : ∀ (m : Fin Θ) (h : Opponent R), IsProbability (fun b => σ h.val (finalType E R C recipient source m h) b) := fun m h =>
    ⟨(σ h.val (finalType E R C recipient source m h)).nonneg,
      (σ h.val (finalType E R C recipient source m h)).finite_total⟩
  have hp := OutputLabels.labelMixture_isProbability (fun _ : Fin Θ => 1/(Θ : ℝ)) hw
    (fun m (h : Opponent R) b => σ h.val (finalType E R C recipient source m h) b) hq
  convert hp using 1

/-- The joint output law is the actual law on the common-label output states.
Each fixed label has a product law; correlation comes from their common prior. -/
theorem physical_output_measure (hRC : R ≠ C) (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy) (a : E.OpponentAction R) :
    (∑ m : Fin Θ, (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).prior (observation E R C recipient source (outputState m)) *
      ∏ h : Opponent R, σ h.val (observation E R C recipient source (outputState m) h.val) (a h)) =
      (v/normalizer R Θ K r v)*outputLaw E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ a := by
  simp_rw [output_prior E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC, observation_output_opponent]
  unfold outputLaw OutputLabels.labelMixture OutputLabels.jointLaw actionMeasure
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

#print axioms physical_output_measure
#print axioms output_mass
end KM.QuantileExtension
