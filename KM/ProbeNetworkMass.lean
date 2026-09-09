import KM.ProbeNetworkReading

/-! One common normalization for original, probe, network-read, internal and
output states. Every added state is included in the raw mass budget. -/
noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeMassIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeMassPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def auxiliaryCount (O A : I → Type) [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
    (R : I) (Q M : ℕ) := Fintype.card (ProbeSeed.Key O A R Q) +
      ManyGateNetwork.auxiliaryCount (InputTypes O A R Q) R M

theorem fullNormalizer_eq {R : I} {Q M : ℕ} {ρ varpi : ℝ} (hρ : 0 < ρ) :
    fullNormalizer O A R Q M ρ varpi = 1+(auxiliaryCount O A R Q M : ℝ)*ρ+varpi := by
  unfold fullNormalizer networkNormalizer ManyGateNetwork.totalWeight auxiliaryCount
  simp only [Nat.cast_add]
  field_simp [ne_of_gt (ProbeSeed.normalizer_pos hρ)]
  unfold ProbeSeed.normalizer
  ring

variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)

theorem prior_seed_atom (ω : ProbeSeed.Atom O A R Q) :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).prior
      (seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv ω) =
      ProbeSeed.rawWeight p ρ ω/fullNormalizer O A R Q M ρ varpi := by
  change (ManyGateNetwork.game
    (ProbeSeed.prior p R ρ hρ) (ProbeSeed.positive_marginals p hO R C hRC ρ hρ)
    R C (recipientType p hO R recipient) last g N Rhigh Rlow Chigh Clow fillerAction
    (ρ/ProbeSeed.normalizer O A R Q ρ) (varpi/ProbeSeed.normalizer O A R Q ρ)
    (div_pos hρ (ProbeSeed.normalizer_pos hρ)) (div_pos hv (ProbeSeed.normalizer_pos hρ))).prior
    (ManyGateNetwork.observation _ _ _ _ (.inl (ProbeSeed.observation R ω))) = _
  rw [ManyGateNetwork.prior_at_atom _ _ R C hRC]
  change ProbeSeed.prior p R ρ hρ (ProbeSeed.observation R ω)/networkNormalizer O A R Q M ρ varpi = _
  rw [ProbeSeed.prior_at_atom p R C hRC]
  exact div_div _ _ _

theorem prior_network_read (n : Fin M) (s : ManyGateNetwork.Source (InputTypes O A R Q) R) :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).prior
      (networkState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv
        (ManyGateNetwork.readExtra n s)) = ρ/fullNormalizer O A R Q M ρ varpi := by
  change (ManyGateNetwork.game
    (ProbeSeed.prior p R ρ hρ) (ProbeSeed.positive_marginals p hO R C hRC ρ hρ)
    R C (recipientType p hO R recipient) last g N Rhigh Rlow Chigh Clow fillerAction
    (ρ/ProbeSeed.normalizer O A R Q ρ) (varpi/ProbeSeed.normalizer O A R Q ρ)
    (div_pos hρ (ProbeSeed.normalizer_pos hρ)) (div_pos hv (ProbeSeed.normalizer_pos hρ))).prior
    (ManyGateNetwork.observation _ _ _ _ (.inr (ManyGateNetwork.readExtra n s))) = _
  rw [ManyGateNetwork.prior_at_atom _ _ R C hRC]
  change (ρ/ProbeSeed.normalizer O A R Q ρ)/networkNormalizer O A R Q M ρ varpi = _
  exact div_div _ _ _

theorem prior_network_pair (n j : Fin M) :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).prior
      (networkState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv
        (ManyGateNetwork.pairExtra n j)) = ρ/fullNormalizer O A R Q M ρ varpi := by
  change (ManyGateNetwork.game
    (ProbeSeed.prior p R ρ hρ) (ProbeSeed.positive_marginals p hO R C hRC ρ hρ)
    R C (recipientType p hO R recipient) last g N Rhigh Rlow Chigh Clow fillerAction
    (ρ/ProbeSeed.normalizer O A R Q ρ) (varpi/ProbeSeed.normalizer O A R Q ρ)
    (div_pos hρ (ProbeSeed.normalizer_pos hρ)) (div_pos hv (ProbeSeed.normalizer_pos hρ))).prior
    (ManyGateNetwork.observation _ _ _ _ (.inr (ManyGateNetwork.pairExtra n j))) = _
  rw [ManyGateNetwork.prior_at_atom _ _ R C hRC]
  change (ρ/ProbeSeed.normalizer O A R Q ρ)/networkNormalizer O A R Q M ρ varpi = _
  exact div_div _ _ _

theorem prior_output :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).prior
      (networkState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv
        ManyGateNetwork.outputExtra) = varpi/fullNormalizer O A R Q M ρ varpi := by
  change (ManyGateNetwork.game
    (ProbeSeed.prior p R ρ hρ) (ProbeSeed.positive_marginals p hO R C hRC ρ hρ)
    R C (recipientType p hO R recipient) last g N Rhigh Rlow Chigh Clow fillerAction
    (ρ/ProbeSeed.normalizer O A R Q ρ) (varpi/ProbeSeed.normalizer O A R Q ρ)
    (div_pos hρ (ProbeSeed.normalizer_pos hρ)) (div_pos hv (ProbeSeed.normalizer_pos hρ))).prior
    (ManyGateNetwork.observation _ _ _ _ (.inr ManyGateNetwork.outputExtra)) = _
  rw [ManyGateNetwork.prior_at_atom _ _ R C hRC]
  change (varpi/ProbeSeed.normalizer O A R Q ρ)/networkNormalizer O A R Q M ρ varpi = _
  exact div_div _ _ _

theorem auxiliary_prior :
    (∑ k : ProbeSeed.Key O A R Q,
      (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).prior
        (seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (.inr k))) +
    (∑ n, ∑ s, (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).prior
      (networkState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv
        (ManyGateNetwork.readExtra n s))) +
    (∑ n, ∑ j, (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).prior
      (networkState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv
        (ManyGateNetwork.pairExtra n j))) =
      (auxiliaryCount O A R Q M : ℝ)*ρ/fullNormalizer O A R Q M ρ varpi := by
  simp_rw [prior_seed_atom p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv,
    prior_network_read p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv,
    prior_network_pair p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv]
  simp only [ProbeSeed.rawWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, auxiliaryCount, ManyGateNetwork.auxiliaryCount, Nat.cast_add, Nat.cast_mul]
  ring

end KM.ProbeNetwork
