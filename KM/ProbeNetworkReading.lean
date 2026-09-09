import KM.ProbeNetworkPriorExpectation

/-! Actual BNE threshold conditions and the uniform 1/Q reading error for
all controller-owned original action coordinates, with every tie allowed. -/
noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeReadingIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeReadingPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)

theorem probe_numerator
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (k : ProbeSeed.Key O A R Q) (a : A C) :
    (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).expectedPayoffNumerator
      σ C (probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv k) a =
      if a = Chigh then
        (σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R k.1) k.2.1
          -threshold R k)/fullNormalizer O A R Q M ρ varpi
      else if a = Clow then 0 else -ρ/fullNormalizer O A R Q M ρ varpi := by
  classical
  rw [probe_numerator_as_integral p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv,
    prior_expectation p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv]
  simp_rw [probeIntegrand_network_zero p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv,
    mul_zero]
  simp only [Finset.sum_const_zero, add_zero, Fintype.sum_sum_type]
  simp_rw [probeIntegrand_original_zero p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv,
    mul_zero]
  simp only [Finset.sum_const_zero, zero_add]
  simp_rw [probeIntegrand_seed_probe p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv,
    mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, ProbeSeed.atomPrior_mass, ProbeSeed.rawWeight]
  by_cases hh : a = Chigh
  · simp only [if_pos hh]
    unfold fullNormalizer
    field_simp [ne_of_gt hρ, ne_of_gt (ProbeSeed.normalizer_pos hρ), ne_of_gt (networkNormalizer_pos hρ hv)]
  · by_cases hl : a = Clow
    · simp only [if_neg hh, if_pos hl, mul_zero, zero_div]
    · simp only [if_neg hh, if_neg hl, mul_neg_one, fullNormalizer]
      ring

theorem every_bne_probe_binary (hC : Chigh ≠ Clow)
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (hσ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).IsBNE σ)
    (k : ProbeSeed.Key O A R Q) :
    BinaryBestResponse
      (σ C (probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv k) Chigh)
      (σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R k.1) k.2.1
        -threshold R k) := by
  have h := (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).bne_binary_best_response_of_numerator
    hσ C (probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv k)
    Chigh Clow hC (by
      intro a hah hal
      rw [probe_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ k a,
        probe_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ k Clow]
      simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hC), ↓reduceIte]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hρ) (fullNormalizer_pos hρ hv))
  rw [probe_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv,
    probe_numerator p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv] at h
  simp only [if_neg (Ne.symm hC), ↓reduceIte, sub_zero] at h
  apply (binaryBestResponse_iff_positive_scale (one_div_pos.mpr (fullNormalizer_pos (O := O) (A := A) (R := R) (Q := Q) (M := M) hρ hv))).mp
  convert h using 1 <;> ring

theorem every_bne_probe_average (hC : Chigh ≠ Clow) (hQ : 0 < Q)
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (hσ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).IsBNE σ)
    (t : O R) (b : A R) :
    |(∑ n : Fin Q, σ C (probeType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (t,b,n)) Chigh)/Q -
      σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R t) b| ≤ 1/Q := by
  apply probe_average_error hQ
    ((σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R t)).nonneg b)
    ((σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R t)).mass_le_one b)
  intro n
  exact every_bne_probe_binary p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv hC σ hσ (t,b,n)

#print axioms every_bne_probe_average
#print axioms every_bne_probe_binary
end KM.ProbeNetwork
