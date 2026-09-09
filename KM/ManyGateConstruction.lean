import KM.ManyGateLayout

/-! Common prior, finite types, and payoff tables for the general-player
network. Original types receive their exact base-game payoff everywhere. -/
noncomputable section
namespace KM.ManyGateNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance manyConstructionIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance manyConstructionPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

structure Specification (O A : I → Type) (R : I) (M : ℕ) where
  input : Fin M → (s : Source O R) → A s.1 → ℝ
  bias : Fin M → ℝ
  coefficient : Fin M → Fin M → ℝ

def Specification.wire {R : I} {M : ℕ} (N : Specification O A R M) (n j : Fin M) : ℝ :=
  if j < n then N.coefficient n j else 0

@[simp] theorem wire_self {R : I} {M : ℕ} (N : Specification O A R M) (n : Fin M) :
    N.wire n n = 0 := by simp [Specification.wire]

def Specification.affineInput {R : I} {M : ℕ} (N : Specification O A R M)
    (x : (s : Source O R) → A s.1 → ℝ) (z : Fin M → ℝ) (n : Fin M) : ℝ :=
  (∑ s, ∑ b, N.input n s b*x s b) + N.bias n + ∑ j, N.wire n j*z j

def auxiliaryCount (O : I → Type) [∀ i, Fintype (O i)] (R : I) (M : ℕ) :=
  M*Fintype.card (Source O R)+M*M

def totalWeight (O : I → Type) [∀ i, Fintype (O i)] (R : I) (M : ℕ) (r varpi : ℝ) :=
  1+(auxiliaryCount O R M : ℝ)*r+varpi

def rawWeight (p : DiscreteProb (∀ i, O i)) {R : I} {M : ℕ} (r varpi : ℝ) : Atom O R M → ℝ
  | .inl t => p t
  | .inr (.inl _) => r
  | .inr (.inr (.inl _)) => r
  | .inr (.inr (.inr _)) => varpi

theorem rawWeight_sum (p : DiscreteProb (∀ i, O i)) {R : I} {M : ℕ} (r varpi : ℝ) :
    ∑ ω : Atom O R M, rawWeight p r varpi ω = totalWeight O R M r varpi := by
  simp only [Fintype.sum_sum_type, rawWeight, DiscreteProb.finite_total,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, nsmul_eq_mul, Nat.cast_mul, Nat.cast_one, one_mul]
  simp only [totalWeight, auxiliaryCount, Nat.cast_add, Nat.cast_mul]
  ring

theorem totalWeight_pos {R : I} {M : ℕ} {r varpi : ℝ} (hr : 0 < r) (hv : 0 < varpi) :
    0 < totalWeight O R M r varpi := by unfold totalWeight; positivity

def atomPrior (p : DiscreteProb (∀ i, O i)) {R : I} {M : ℕ} (r varpi : ℝ)
    (hr : 0 < r) (hv : 0 < varpi) : DiscreteProb (Atom O R M) := NoisePrior.ofFinite
  (fun ω => rawWeight p r varpi ω / totalWeight O R M r varpi) (by
    constructor
    · intro ω
      apply div_nonneg _ (totalWeight_pos hr hv).le
      rcases ω with t | (ns | (nj | u))
      · exact p.nonneg t
      all_goals simp only [rawWeight]; positivity
    · rw [← Finset.sum_div, rawWeight_sum]
      exact div_self (ne_of_gt (totalWeight_pos hr hv)))

@[simp] theorem atomPrior_mass (p : DiscreteProb (∀ i, O i)) {R : I} {M : ℕ}
    (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi) (ω : Atom O R M) :
    atomPrior p r varpi hr hv ω = rawWeight p r varpi ω/totalWeight O R M r varpi := rfl

/-- Exactly positive finite original marginals; joint atoms may have mass zero. -/
def PositiveOriginalMarginals (p : DiscreteProb (∀ i, O i)) : Prop :=
  ∀ i t, ∃ v : ∀ i, O i, v i = t ∧ 0 < p v

theorem locallyPositive (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
    (R C : I) (recipient : O R) {M : ℕ} (last : Fin M)
    (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi) :
    TrimmedFiniteStateBuilder.LocallyPositive (atomPrior p r varpi hr hv)
      (rawObserve R C recipient last) := by
  intro ω i
  rcases ω with t | (ns | (nj | u))
  · obtain ⟨v, he, hp⟩ := hO i (t i)
    exact ⟨.inl v, congrArg Sum.inl he, div_pos hp (totalWeight_pos hr hv)⟩
  · exact ⟨.inr (.inl ns), rfl, div_pos hr (totalWeight_pos hr hv)⟩
  · exact ⟨.inr (.inr (.inl nj)), rfl, div_pos hr (totalWeight_pos hr hv)⟩
  · exact ⟨.inr (.inr (.inr u)), rfl, div_pos hv (totalWeight_pos hr hv)⟩

abbrev Types (R C : I) (recipient : O R) {M : ℕ} (last : Fin M) :=
  TrimmedFiniteStateBuilder.Types (rawObserve R C recipient last)

def observation (R C : I) (recipient : O R) {M : ℕ} (last : Fin M) :=
  TrimmedFiniteStateBuilder.observation (rawObserve R C recipient last)

def originalType (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
    (R C : I) (recipient : O R) {M : ℕ} (last : Fin M) (i : I) (t : O i) :
    Types R C recipient last i :=
  ⟨.inl t, .inl (hO i t).choose, congrArg Sum.inl (hO i t).choose_spec.1⟩

def controllerType (R C : I) (recipient : O R) {M : ℕ} (last n : Fin M) :
    Types R C recipient last R :=
  ⟨.inr (.inl n), .inr (pairExtra n n), pair_at_controller R C recipient last n n⟩

def outputType (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ} (last n : Fin M) :
    Types R C recipient last C :=
  ⟨.inr (.inl n), .inr (pairExtra n n), pair_at_output R C hRC recipient last n n⟩

def fillerType (R C : I) (recipient : O R) {M : ℕ} (last : Fin M)
    (s : Extra O R M) (i : I)
    (hf : rawObserve R C recipient last (.inr s) i = .inr (.inr s)) :
    Types R C recipient last i := ⟨.inr (.inr s), .inr s, hf⟩

@[simp] theorem observation_read_controller (R C : I) (recipient : O R) {M : ℕ}
    (last n : Fin M) (s : Source O R) :
    observation R C recipient last (.inr (readExtra n s)) R = controllerType R C recipient last n :=
  Subtype.ext (read_at_controller R C recipient last n s)

@[simp] theorem observation_read_source (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
    (R C : I) (recipient : O R) {M : ℕ} (last n : Fin M) (s : Source O R) :
    observation R C recipient last (.inr (readExtra n s)) s.1 =
      originalType p hO R C recipient last s.1 s.2 :=
  Subtype.ext (read_at_source R C recipient last n s)

@[simp] theorem observation_pair_controller (R C : I) (recipient : O R) {M : ℕ}
    (last n j : Fin M) :
    observation R C recipient last (.inr (pairExtra n j)) R = controllerType R C recipient last n :=
  Subtype.ext (pair_at_controller R C recipient last n j)

@[simp] theorem observation_pair_output (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ}
    (last n j : Fin M) :
    observation R C recipient last (.inr (pairExtra n j)) C = outputType R C hRC recipient last j :=
  Subtype.ext (pair_at_output R C hRC recipient last n j)

@[simp] theorem observation_output_output (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ}
    (last : Fin M) :
    observation R C recipient last (.inr outputExtra) C = outputType R C hRC recipient last last :=
  Subtype.ext (output_at_output R C hRC recipient last)

def controllerPayoff {R C : I} {M : ℕ} (N : Specification O A R M)
    (Rhigh Rlow : A R) (Chigh : A C) (r : ℝ) (a : ActionProfile I A) : Atom O R M → ℝ
  | .inl _ => 0
  | .inr (.inl ns) => GateExtension.helperPayoff Rhigh Rlow (N.input ns.1 ns.2 (a ns.2.1)/r) (a R)
  | .inr (.inr (.inl nj)) => GateExtension.helperPayoff Rhigh Rlow
      ((if nj.1 = nj.2 then N.bias nj.1-(if a C = Chigh then 1 else 0)
        else N.wire nj.1 nj.2*(if a C = Chigh then 1 else 0))/r) (a R)
  | .inr (.inr (.inr _)) => 0

def outputPayoff {R C : I} {M : ℕ} (Rhigh : A R) (Chigh Clow : A C) (r : ℝ)
    (a : ActionProfile I A) : Atom O R M → ℝ
  | .inr (.inr (.inl nj)) => if nj.1 = nj.2 then GateExtension.helperPayoff Chigh Clow
      (((if a R = Rhigh then 1 else 0)-1/2)/r) (a C) else 0
  | _ => 0

def atomPayoff (R C : I) (recipient : O R) {M : ℕ} (last : Fin M)
    (g : BaseGame I A) (N : Specification O A R M)
    (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i) (r : ℝ)
    (i : I) (a : ActionProfile I A) (ω : Atom O R M) : ℝ :=
  match rawObserve R C recipient last ω i with
  | .inl _ => g i a
  | .inr (.inl _) =>
      if i = R then controllerPayoff N Rhigh Rlow Chigh r a ω
      else if i = C then outputPayoff Rhigh Chigh Clow r a ω else 0
  | .inr (.inr _) => if a i = fillerAction i then 1 else 0

variable (p : DiscreteProb (∀ i, O i)) (hO : PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : Specification O A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

def game : Elaboration I A := TrimmedFiniteStateBuilder.build
  (atomPrior p r varpi hr hv) (rawObserve R C recipient last)
  (locallyPositive p hO R C recipient last r varpi hr hv)
  (atomPayoff R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r)

theorem game_finite :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).IsFinite :=
  TrimmedFiniteStateBuilder.build_finite _ _ _ _

include hRC in
theorem original_normal (i : I) (t : O i) :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).IsNormal g i
      (originalType p hO R C recipient last i t) := by
  apply (TrimmedFiniteStateBuilder.normal_iff _ _ _ _
    (rawObserve_injective R C hRC recipient last) g i _).mpr
  intro ω hω _ a
  change rawObserve R C recipient last ω i = .inl t at hω
  simp only [atomPayoff, hω]

include hRC in
theorem prior_at_atom (ω : Atom O R M) :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).prior
      (observation R C recipient last ω) = rawWeight p r varpi ω/totalWeight O R M r varpi :=
  TrimmedFiniteStateBuilder.prior_at_atom _ _ _ _
    (rawObserve_injective R C hRC recipient last) ω

include hRC in
theorem payoff_at_atom (i : I) (a : ActionProfile I A) (ω : Atom O R M) :
    (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).payoff i a
      (observation R C recipient last ω) =
      atomPayoff R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r i a ω :=
  FiniteStateBuilder.atomPayoff_at_atom _
    (TrimmedFiniteStateBuilder.observation_injective _ (rawObserve_injective R C hRC recipient last)) _ i a ω

theorem game_bne_exists :
    ∃ σ, (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).IsBNE σ := by
  letI : ∀ i, Nonempty (A i) := fun i => ⟨fillerAction i⟩
  exact (game p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv).bne_exists
    (game_finite p hO R C recipient last g N Rhigh Rlow Chigh Clow fillerAction r varpi hr hv)

end KM.ManyGateNetwork
