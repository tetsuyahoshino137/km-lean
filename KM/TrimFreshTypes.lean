import KM.FiniteExtension

/-! Only new labels are trimmed to their observed range; every old type
retains its simple sum inclusion. This supports repeated finite extensions. -/
noncomputable section
namespace KM.TrimFreshTypes
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
  {T : I → Type} [∀ i, Fintype (T i)] {X : Type} [Fintype X]
  (o : X → ∀ i, E.Types i ⊕ T i)

def Fresh (i : I) : Type := {h : T i // ∃ x, o x i = .inr h}
instance freshFintype (i : I) : Fintype (Fresh E o i) :=
  Fintype.ofFinite {h : T i // ∃ x, o x i = .inr h}

def observe (x : X) (i : I) : E.Types i ⊕ Fresh E o i :=
  match he : o x i with
  | .inl t => .inl t
  | .inr h => .inr ⟨h,x,he⟩

theorem forget_observe (x : X) (i : I) :
    Sum.map id Subtype.val (observe E o x i) = o x i := by
  unfold observe
  split <;> simp_all

theorem observe_old (x : X) (i : I) (t : E.Types i) (ht : o x i=.inl t) :
    observe E o x i=.inl t := by
  unfold observe
  split <;> simp_all

theorem observe_new (x : X) (i : I) (h : Fresh E o i) (hh : o x i=.inr h.val) :
    observe E o x i=.inr h := by
  unfold observe
  split <;> simp_all [Subtype.ext_iff]

theorem reachable : ∀ (i : I) (h : Fresh E o i), ∃ x, observe E o x i=.inr h := by
  intro i h
  obtain ⟨x,hx⟩ := h.property
  exact ⟨x, observe_new E o x i h hx⟩

theorem observe_injective (ho : Function.Injective o) : Function.Injective (observe E o) := by
  intro x y h
  apply ho
  funext i
  rw [← forget_observe E o x i, ← forget_observe E o y i]
  exact congrArg (Sum.map id Subtype.val) (congrFun h i)

theorem fresh_at_each_atom (hfresh : ∀ x, ∃ (i : I) (h : T i), o x i=.inr h) :
    ∀ x, ∃ (i : I) (h : Fresh E o i), observe E o x i=.inr h := by
  intro x
  obtain ⟨i,h,hh⟩ := hfresh x
  exact ⟨i,⟨h,x,hh⟩,observe_new E o x i ⟨h,x,hh⟩ hh⟩

#print axioms observe_injective
end KM.TrimFreshTypes
