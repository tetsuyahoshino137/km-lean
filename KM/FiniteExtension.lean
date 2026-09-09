import KM.ManyGateInterfaces

/-! Explicit finite state extensions on the same strategic players.
All old types are retained, and new type reachability is checked atomwise. -/
noncomputable section
namespace KM.FiniteExtension
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
  {H : I → Type} [∀ i, Fintype (H i)] {X : Type} [Fintype X]
local instance extensionIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance extensionPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Types (E : Elaboration I A) (H : I → Type) (i : I) := E.Types i ⊕ H i
abbrev Atom := E.State ⊕ X

def observe (o : X → ∀ i, Types E H i) : Atom E (X := X) → ∀ i, Types E H i
  | .inl t => fun i => .inl (t i)
  | .inr x => o x

def normalizer (w : X → ℝ) : ℝ := 1+∑ x, w x

theorem normalizer_pos (w : X → ℝ) (hw : ∀ x, 0 < w x) : 0 < normalizer w := by
  have hs := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) => (hw x).le)
  unfold normalizer
  linarith

def rawWeight (w : X → ℝ) : Atom E (X := X) → ℝ
  | .inl t => E.prior t
  | .inr x => w x

def atomPrior (w : X → ℝ) (hw : ∀ x, 0 < w x) : DiscreteProb (Atom E (X := X)) :=
  NoisePrior.ofFinite (fun ω => rawWeight E w ω/normalizer w) ⟨by
    intro ω
    apply div_nonneg _ (normalizer_pos w hw).le
    cases ω with
    | inl t => exact E.prior.nonneg t
    | inr x => exact (hw x).le, by
    rw [← Finset.sum_div, Fintype.sum_sum_type]
    simp only [rawWeight, E.prior.finite_total]
    exact div_self (normalizer_pos w hw).ne'⟩

@[simp] theorem atomPrior_mass (w : X → ℝ) (hw : ∀ x, 0 < w x) (ω : Atom E (X := X)) :
    atomPrior E w hw ω = rawWeight E w ω/normalizer w := rfl

theorem observe_injective (o : X → ∀ i, Types E H i) (ho : Function.Injective o)
    (hfresh : ∀ x, ∃ (i : I) (h : H i), o x i = .inr h) : Function.Injective (observe E o) := by
  intro ω η he
  cases ω with
  | inl t =>
      cases η with
      | inl s =>
          congr 1
          funext i
          exact Sum.inl.inj (congrFun he i)
      | inr y =>
          obtain ⟨i, h, hi⟩ := hfresh y
          have hc := congrFun he i
          simp only [observe, hi] at hc
          exact Sum.noConfusion hc
  | inr x =>
      cases η with
      | inl t =>
          obtain ⟨i, h, hi⟩ := hfresh x
          have hc := congrFun he i
          simp only [observe, hi] at hc
          exact Sum.noConfusion hc
      | inr y => exact congrArg Sum.inr (ho he)

theorem reachable (o : X → ∀ i, Types E H i)
    (hnew : ∀ (i : I) (h : H i), ∃ x, o x i = .inr h)
    (w : X → ℝ) (hw : ∀ x, 0 < w x) :
    ∀ i ti, ∃ ω, observe E o ω i = ti ∧ 0 < atomPrior E w hw ω := by
  intro i ti
  cases ti with
  | inl t =>
      obtain ⟨s, hs, hp⟩ := (ManyGateNetwork.positiveOriginalMarginals_iff E.prior).mpr
        E.positive_marginal i t
      exact ⟨.inl s, congrArg Sum.inl hs, div_pos hp (normalizer_pos w hw)⟩
  | inr h =>
      obtain ⟨x, hx⟩ := hnew i h
      exact ⟨.inr x, hx, div_pos (hw x) (normalizer_pos w hw)⟩

variable (o : X → ∀ i, Types E H i)
  (hnew : ∀ (i : I) (h : H i), ∃ x, o x i = .inr h)
  (w : X → ℝ) (hw : ∀ x, 0 < w x)
  (u : I → ActionProfile I A → Atom E (X := X) → ℝ)

def game : Elaboration I A :=
  FiniteStateBuilder.build (atomPrior E w hw) (observe E o) (reachable E o hnew w hw) u

instance game_types_fintype (i : I) : Fintype ((game E o hnew w hw u).Types i) :=
  inferInstanceAs (Fintype (Types E H i))

def restrict (σ : (game E o hnew w hw u).Strategy) : E.Strategy := fun i ti => σ i (.inl ti)

theorem game_finite : (game E o hnew w hw u).IsFinite :=
  FiniteStateBuilder.build_finite _ _ _ _

theorem game_bne_exists [∀ i, Nonempty (A i)] : ∃ σ, (game E o hnew w hw u).IsBNE σ :=
  FiniteStateBuilder.build_bne_exists _ _ _ _

theorem prior_at_atom (ho : Function.Injective o)
    (hfresh : ∀ x, ∃ (i : I) (h : H i), o x i = .inr h) (ω : Atom E (X := X)) :
    (game E o hnew w hw u).prior (observe E o ω) = rawWeight E w ω/normalizer w :=
  FiniteStateBuilder.build_prior_at_atom _ _ _ _ (observe_injective E o ho hfresh) ω

#print axioms game_bne_exists
end KM.FiniteExtension
