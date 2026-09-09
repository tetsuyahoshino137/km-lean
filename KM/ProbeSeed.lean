import KM.PayoffReplacement
import KM.Probe

/-! A finite seed prior appending threshold probes for every coordinate of
the controller host's original types. Original atoms keep their raw mass.
Every other position receives an auxiliary type carrying the probe label. -/
noncomputable section
namespace KM.ProbeSeed
open scoped BigOperators
variable {I : Type} [Fintype I] (O A : I → Type)
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance seedIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance seedPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Key (R : I) (Q : ℕ) := O R × A R × Fin Q
abbrev Atom (R : I) (Q : ℕ) := (∀ i, O i) ⊕ Key O A R Q
abbrev RawTypes (R : I) (Q : ℕ) (i : I) := O i ⊕ Key O A R Q

variable {O A}
def rawObserve (R : I) {Q : ℕ} : Atom O A R Q → ∀ i, RawTypes O A R Q i
  | .inl t, i => .inl (t i)
  | .inr k, i => if h : i = R then .inl (h.symm ▸ k.1) else .inr k

@[simp] theorem raw_probe_owner (R : I) {Q : ℕ} (k : Key O A R Q) :
    rawObserve R (.inr k) R = .inl k.1 := by simp [rawObserve]

@[simp] theorem raw_probe_aux (R : I) {Q : ℕ} (k : Key O A R Q) (i : I) (hi : i ≠ R) :
    rawObserve R (.inr k) i = .inr k := by simp [rawObserve, hi]

theorem rawObserve_injective (R C : I) (hRC : R ≠ C) {Q : ℕ} :
    Function.Injective (rawObserve (O := O) (A := A) (Q := Q) R) := by
  intro ω η h
  rcases ω with t | k <;> rcases η with v | l
  · congr 1
    funext i
    exact Sum.inl.inj (congrFun h i)
  · have hc := congrFun h C
    simp [rawObserve, Ne.symm hRC] at hc
  · have hc := congrFun h C
    simp [rawObserve, Ne.symm hRC] at hc
  · have hc := congrFun h C
    have hk : k = l := by simpa [rawObserve, Ne.symm hRC] using hc
    exact congrArg Sum.inr hk

abbrev Types (R : I) (Q : ℕ) := TrimmedFiniteStateBuilder.Types (rawObserve (O := O) (A := A) (Q := Q) R)

def observation (R : I) {Q : ℕ} :=
  TrimmedFiniteStateBuilder.observation (rawObserve (O := O) (A := A) (Q := Q) R)

def originalType (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
    (R : I) {Q : ℕ} (i : I) (t : O i) : Types (O := O) (A := A) R Q i :=
  ⟨.inl t, .inl (hO i t).choose, congrArg Sum.inl (hO i t).choose_spec.1⟩

def auxiliaryType (R : I) {Q : ℕ} (i : I) (hi : i ≠ R) (k : Key O A R Q) :
    Types (O := O) (A := A) R Q i :=
  ⟨.inr k, .inr k, raw_probe_aux R k i hi⟩

@[simp] theorem observation_original (p : DiscreteProb (∀ i, O i))
    (hO : ManyGateNetwork.PositiveOriginalMarginals p) (R : I) {Q : ℕ} (t : ∀ i, O i) (i : I) :
    observation (A := A) (Q := Q) R (.inl t) i = originalType p hO R i (t i) := Subtype.ext rfl

@[simp] theorem observation_probe_owner (p : DiscreteProb (∀ i, O i))
    (hO : ManyGateNetwork.PositiveOriginalMarginals p) (R : I) {Q : ℕ} (k : Key O A R Q) :
    observation R (.inr k) R = originalType p hO R R k.1 := Subtype.ext (raw_probe_owner R k)

@[simp] theorem observation_probe_aux (R : I) {Q : ℕ} (k : Key O A R Q) (i : I) (hi : i ≠ R) :
    observation R (.inr k) i = auxiliaryType R i hi k := Subtype.ext (raw_probe_aux R k i hi)

def normalizer (O A : I → Type) [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
    (R : I) (Q : ℕ) (ρ : ℝ) := 1+(Fintype.card (Key O A R Q) : ℝ)*ρ

theorem normalizer_pos {R : I} {Q : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    0 < normalizer O A R Q ρ := by unfold normalizer; positivity

def rawWeight (p : DiscreteProb (∀ i, O i)) {R : I} {Q : ℕ} (ρ : ℝ) : Atom O A R Q → ℝ
  | .inl t => p t
  | .inr _ => ρ

def atomPrior (p : DiscreteProb (∀ i, O i)) {R : I} {Q : ℕ} (ρ : ℝ) (hρ : 0 < ρ) :
    DiscreteProb (Atom O A R Q) := NoisePrior.ofFinite
  (fun ω => rawWeight p ρ ω/normalizer O A R Q ρ) (by
    constructor
    · intro ω
      apply div_nonneg _ (normalizer_pos hρ).le
      rcases ω with t | k
      · exact p.nonneg t
      · exact hρ.le
    · rw [← Finset.sum_div]
      have hs : (∑ ω : Atom O A R Q, rawWeight p ρ ω) = normalizer O A R Q ρ := by
        simp [Fintype.sum_sum_type, rawWeight, DiscreteProb.finite_total, normalizer]
      rw [hs]
      exact div_self (ne_of_gt (normalizer_pos hρ)))

@[simp] theorem atomPrior_mass (p : DiscreteProb (∀ i, O i)) {R : I} {Q : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (ω : Atom O A R Q) :
    atomPrior p ρ hρ ω = rawWeight p ρ ω/normalizer O A R Q ρ := rfl

theorem locallyPositive (p : DiscreteProb (∀ i, O i))
    (hO : ManyGateNetwork.PositiveOriginalMarginals p) (R : I) {Q : ℕ} (ρ : ℝ) (hρ : 0 < ρ) :
    TrimmedFiniteStateBuilder.LocallyPositive (atomPrior p ρ hρ)
      (rawObserve (A := A) (Q := Q) R) := by
  intro ω i
  rcases ω with t | k
  · obtain ⟨v, hv, hp⟩ := hO i (t i)
    exact ⟨.inl v, congrArg Sum.inl hv, div_pos hp (normalizer_pos hρ)⟩
  · exact ⟨.inr k, rfl, div_pos hρ (normalizer_pos hρ)⟩

def prior (p : DiscreteProb (∀ i, O i)) (R : I) {Q : ℕ} (ρ : ℝ) (hρ : 0 < ρ) :
    DiscreteProb (∀ i, Types (O := O) (A := A) R Q i) :=
  NoisePrior.pushforward (atomPrior p ρ hρ) (observation R)

theorem prior_at_atom (p : DiscreteProb (∀ i, O i)) (R C : I) (hRC : R ≠ C)
    {Q : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (ω : Atom O A R Q) :
    prior p R ρ hρ (observation R ω) = rawWeight p ρ ω/normalizer O A R Q ρ := by
  classical
  have hinj := TrimmedFiniteStateBuilder.observation_injective _ (rawObserve_injective (O := O) (A := A) R C hRC (Q := Q))
  simp only [prior, observation, NoisePrior.pushforward, NoisePrior.ofFinite, NoisePrior.pushMass,
    hinj.eq_iff]
  simp [atomPrior_mass]

theorem positive_marginals (p : DiscreteProb (∀ i, O i))
    (hO : ManyGateNetwork.PositiveOriginalMarginals p) (R C : I) (hRC : R ≠ C)
    {Q : ℕ} (ρ : ℝ) (hρ : 0 < ρ) :
    ManyGateNetwork.PositiveOriginalMarginals (prior (A := A) (Q := Q) p R ρ hρ) := by
  intro i ti
  obtain ⟨ω, he, hp⟩ := TrimmedFiniteStateBuilder.reachable (atomPrior p ρ hρ)
    (rawObserve (A := A) (Q := Q) R) (locallyPositive p hO R ρ hρ) i ti
  refine ⟨observation R ω, he, ?_⟩
  rw [prior_at_atom p R C hRC]
  exact hp

end KM.ProbeSeed
