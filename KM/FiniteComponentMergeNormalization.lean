import KM.FiniteComponentMergeLaws

/-! Raw masses versus normalized component probabilities. Original raw mass
is counted exactly once because the raw mixture weights sum to one. -/
noncomputable section
namespace KM.FiniteComponentMerge
open scoped BigOperators
variable {K : Type} [Fintype K]

/-- Components of total raw mass W are mixed with raw weights θ. -/
def rawNormalizer (θ : DiscreteProb K) (W : K → ℝ) : ℝ := ∑ k, θ k * W k

theorem rawNormalizer_pos (θ : DiscreteProb K) (W : K → ℝ) (hW : ∀ k, 0 < W k) :
    0 < rawNormalizer θ W := by
  have hp : 0 < ∑ k, θ k := by rw [θ.finite_total]; norm_num
  obtain ⟨k,hk,hθ⟩ := (Finset.sum_pos_iff_of_nonneg (fun k _ => θ.nonneg k)).mp hp
  exact (Finset.sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (θ.nonneg j) (hW j).le)).mpr
    ⟨k,hk,mul_pos hθ (hW k)⟩

/-- The normalized mixture weight includes the component normalizer W_k. -/
def normalizedWeights (θ : DiscreteProb K) (W : K → ℝ) (hW : ∀ k, 0 < W k) :
    DiscreteProb K := NoisePrior.ofFinite (fun k => θ k * W k / rawNormalizer θ W)
      ⟨fun k => div_nonneg (mul_nonneg (θ.nonneg k) (hW k).le)
        (rawNormalizer_pos θ W hW).le, by
        rw [← Finset.sum_div]
        exact div_self (rawNormalizer_pos θ W hW).ne'⟩

theorem normalizedWeights_pos (θ : DiscreteProb K) (hθ : ∀ k, 0 < θ k)
    (W : K → ℝ) (hW : ∀ k, 0 < W k) (k : K) :
    0 < normalizedWeights θ W hW k :=
  div_pos (mul_pos (hθ k) (hW k)) (rawNormalizer_pos θ W hW)

theorem normalized_raw_factor (θ : DiscreteProb K) (W : K → ℝ)
    (hW : ∀ k, 0 < W k) (k : K) (x : ℝ) :
    normalizedWeights θ W hW k * (x / W k) = θ k * x / rawNormalizer θ W := by
  change (θ k * W k / rawNormalizer θ W) * (x / W k) = _
  field_simp [(hW k).ne', (rawNormalizer_pos θ W hW).ne']
  <;> ring

/-- Request varpi_k/θ_k inside component k to recover varpi_k after raw mixing. -/
theorem normalized_requested_output (θ : DiscreteProb K) (hθ : ∀ k, 0 < θ k)
    (W : K → ℝ) (hW : ∀ k, 0 < W k) (k : K) (varpi : ℝ) :
    normalizedWeights θ W hW k * ((varpi / θ k) / W k) =
      varpi / rawNormalizer θ W := by
  rw [normalized_raw_factor]
  field_simp [(hθ k).ne']
  <;> ring

theorem rawNormalizer_decomposition (θ : DiscreteProb K) (W aux output : K → ℝ)
    (hW : ∀ k, W k = 1 + aux k + output k) :
    rawNormalizer θ W = 1 + (∑ k, θ k * aux k) + ∑ k, θ k * output k := by
  unfold rawNormalizer
  simp_rw [hW, mul_add, mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, θ.finite_total]

theorem rawNormalizer_requested_outputs (θ : DiscreteProb K) (hθ : ∀ k, 0 < θ k)
    (W aux varpi : K → ℝ) (hW : ∀ k, W k = 1 + aux k + varpi k / θ k) :
    rawNormalizer θ W = 1 + (∑ k, θ k * aux k) + ∑ k, varpi k := by
  rw [rawNormalizer_decomposition θ W aux (fun k => varpi k / θ k) hW]
  congr 2
  funext k
  field_simp [(hθ k).ne']

variable {I : Type} [Fintype I] {A O : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]
  (E : K → Elaboration I A) [∀ k i, Fintype ((E k).Types i)]
  (original : ∀ k i, O i → (E k).Types i)
  (hinj : ∀ k i, Function.Injective (original k i))
local instance mergeNormIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergeNormPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

include hinj in
/-- Exact original prior after merging normalized components: one copy of p. -/
theorem original_prior_of_common_raw (θ : DiscreteProb K) (W : K → ℝ)
    (hW : ∀ k, 0 < W k) (p : DiscreteProb (∀ i, O i))
    (hp : ∀ k o, (E k).prior (componentOriginalState E original k o) = p o / W k)
    (o : ∀ i, O i) :
    prior E original (normalizedWeights θ W hW) (originalState E original o) =
      p o / rawNormalizer θ W := by
  rw [prior_at_original_state E original hinj]
  simp_rw [hp, normalized_raw_factor]
  rw [← Finset.sum_div, ← Finset.sum_mul, θ.finite_total, one_mul]

/-- Private output states preserve their prescribed raw mass under normalization. -/
theorem helper_prior_of_raw (θ : DiscreteProb K) (W : K → ℝ)
    (hW : ∀ k, 0 < W k) (k : K) (t : (E k).State) (i : I)
    (ht : t i ∉ Set.range (original k i)) (m : ℝ)
    (hm : (E k).prior t = m / W k) :
    prior E original (normalizedWeights θ W hW) (embedState E original k t) =
      θ k * m / rawNormalizer θ W := by
  rw [prior_at_helper_atom E original _ k t i ht, hm, normalized_raw_factor]

end KM.FiniteComponentMerge
