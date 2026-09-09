import KM.FiniteExtensionTransfer

/-! A reusable concrete payoff assignment: real original types receive g at
every old and added state, old helpers are passive at every added state. -/
noncomputable section
namespace KM.FiniteExtension
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
  {H : I → Type} [∀ i, Fintype (H i)] {X : Type} [Fintype X]
local instance normalExtensionPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (o : X → ∀ i, Types E H i) (S : (i : I) → Set (E.Types i))
  (g : BaseGame I A) (v : I → ActionProfile I A → X → ℝ)

def normalPayoff (i : I) (a : ActionProfile I A) : Atom E (X := X) → ℝ
  | .inl t => if t i ∈ S i then g i a else E.payoff i a t
  | .inr x => match o x i with
      | .inl ti => if ti ∈ S i then g i a else 0
      | .inr _ => v i a x

theorem normalPayoff_old (i : I) (ti : E.Types i) (hti : ti ∉ S i)
    (t : E.State) (ht : t i=ti) (a : ActionProfile I A) :
    normalPayoff E o S g v i a (.inl t)=E.payoff i a t := by
  simp [normalPayoff, ht, hti]

theorem normalPayoff_passive (i : I) (ti : E.Types i) (hti : ti ∉ S i)
    (x : X) (hx : o x i=.inl ti) (a : ActionProfile I A) :
    normalPayoff E o S g v i a (.inr x)=0 := by
  simp [normalPayoff, hx, hti]

variable (hnew : ∀ (i : I) (h : H i), ∃ x, o x i = .inr h)
  (w : X → ℝ) (hw : ∀ x, 0 < w x)
  (ho : Function.Injective o) (hfresh : ∀ x, ∃ (i : I) (h : H i), o x i = .inr h)

include ho hfresh in
theorem normal_game_original (i : I) (ti : E.Types i) (hti : ti ∈ S i) :
    (game E o hnew w hw (normalPayoff E o S g v)).IsNormal g i (.inl ti) := by
  apply (FiniteStateBuilder.build_normal_iff _ _ _ _ (observe_injective E o ho hfresh) g i (.inl ti)).mpr
  intro ω hω _ a
  cases ω with
  | inl t =>
      have ht : t i=ti := Sum.inl.inj hω
      simp [normalPayoff, ht, hti]
  | inr x =>
      change o x i=.inl ti at hω
      simp [normalPayoff, hω, hti]

include ho hfresh in
theorem normal_game_restrict_bne (hzero : ∀ i ti, ti ∈ S i → E.IsNormal 0 i ti)
    (σ : (game E o hnew w hw (normalPayoff E o S g v)).Strategy)
    (hσ : (game E o hnew w hw (normalPayoff E o S g v)).IsBNE σ) :
    E.IsBNE (restrict E o hnew w hw (normalPayoff E o S g v) σ) :=
  restrict_bne E o hnew w hw (normalPayoff E o S g v) ho hfresh S hzero
    (normalPayoff_old E o S g v) (normalPayoff_passive E o S g v) σ hσ

#print axioms normal_game_restrict_bne
#print axioms normal_game_original
end KM.FiniteExtension
