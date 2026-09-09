import KM.TrimmedFiniteStateBuilder
import KM.GateNetworkRealization

/-! The actual finite state layout for gates on an arbitrary finite existing
player set. Every unused position receives a fresh state-specific filler type.
Coordinates owned by any player other than the controller host are direct
inputs; the controller host's own original coordinates still require probes. -/
noncomputable section
namespace KM.ManyGateNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] (O : I → Type) [∀ i, Fintype (O i)]
local instance manyGateIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance manyGatePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Source (R : I) := Σ j : {j : I // j ≠ R}, O j
abbrev Extra (R : I) (M : ℕ) := (Fin M × Source O R) ⊕ ((Fin M × Fin M) ⊕ Unit)
abbrev Atom (R : I) (M : ℕ) := (∀ i, O i) ⊕ Extra O R M
abbrev RawTypes (R : I) (M : ℕ) (i : I) := O i ⊕ (Fin M ⊕ Extra O R M)

variable {O}
def readExtra {R : I} {M : ℕ} (n : Fin M) (s : Source O R) : Extra O R M := .inl (n,s)
def pairExtra {R : I} {M : ℕ} (n j : Fin M) : Extra O R M := .inr (.inl (n,j))
def outputExtra {R : I} {M : ℕ} : Extra O R M := .inr (.inr ())

def extraObserve (R C : I) (recipient : O R) {M : ℕ} (last : Fin M)
    (ω : Extra O R M) (i : I) : RawTypes O R M i :=
  match ω with
  | .inl ns =>
      if h : i = R then .inr (.inl ns.1)
      else if h : i = ns.2.1 then .inl (h.symm ▸ ns.2.2) else .inr (.inr ω)
  | .inr (.inl nj) =>
      if i = R then .inr (.inl nj.1)
      else if i = C then .inr (.inl nj.2) else .inr (.inr ω)
  | .inr (.inr _) =>
      if h : i = R then .inl (h.symm ▸ recipient)
      else if i = C then .inr (.inl last) else .inr (.inr ω)

def rawObserve (R C : I) (recipient : O R) {M : ℕ} (last : Fin M) :
    Atom O R M → ∀ i, RawTypes O R M i
  | .inl t, i => .inl (t i)
  | .inr ω, i => extraObserve R C recipient last ω i

@[simp] theorem read_at_controller (R C : I) (recipient : O R) {M : ℕ}
    (last n : Fin M) (s : Source O R) :
    rawObserve R C recipient last (.inr (readExtra n s)) R = .inr (.inl n) := by
  simp [rawObserve, extraObserve, readExtra]

@[simp] theorem read_at_source (R C : I) (recipient : O R) {M : ℕ}
    (last n : Fin M) (s : Source O R) :
    rawObserve R C recipient last (.inr (readExtra n s)) s.1 = .inl s.2 := by
  simp [rawObserve, extraObserve, readExtra, s.1.property]

@[simp] theorem pair_at_controller (R C : I) (recipient : O R) {M : ℕ}
    (last n j : Fin M) :
    rawObserve R C recipient last (.inr (pairExtra n j)) R = .inr (.inl n) := by
  simp [rawObserve, extraObserve, pairExtra]

@[simp] theorem pair_at_output (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ}
    (last n j : Fin M) :
    rawObserve R C recipient last (.inr (pairExtra n j)) C = .inr (.inl j) := by
  simp [rawObserve, extraObserve, pairExtra, Ne.symm hRC]

@[simp] theorem output_at_controller (R C : I) (recipient : O R) {M : ℕ}
    (last : Fin M) :
    rawObserve R C recipient last (.inr outputExtra) R = .inl recipient := by
  simp [rawObserve, extraObserve, outputExtra]

@[simp] theorem output_at_output (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ}
    (last : Fin M) :
    rawObserve R C recipient last (.inr outputExtra) C = .inr (.inl last) := by
  simp [rawObserve, extraObserve, outputExtra, Ne.symm hRC]

/-- The source is the only original type occurring in a read state. -/
theorem read_original_iff (R C : I) (recipient : O R) {M : ℕ}
    (last n : Fin M) (s : Source O R) (i : I) :
    (∃ t : O i, rawObserve R C recipient last (.inr (readExtra n s)) i = .inl t) ↔
      i = s.1 := by
  by_cases hiR : i = R
  · subst i
    simp only [read_at_controller, Sum.inr_ne_inl, exists_false, false_iff]
    exact Ne.symm s.1.property
  · by_cases his : i = s.1
    · subst i
      simp only [read_at_source, Sum.inl.injEq, exists_eq', true_iff]
    · simp [rawObserve, extraObserve, readExtra, hiR, his]

theorem pair_not_original (R C : I) (recipient : O R) {M : ℕ}
    (last n j : Fin M) (i : I) (t : O i) :
    rawObserve R C recipient last (.inr (pairExtra n j)) i ≠ .inl t := by
  simp only [rawObserve, extraObserve, pairExtra]
  split_ifs <;> simp

/-- A filler tag is used at exactly its own extra state. -/
theorem filler_tag_unique (R C : I) (recipient : O R) {M : ℕ}
    (last : Fin M) (ω : Atom O R M) (i : I) (s : Extra O R M)
    (h : rawObserve R C recipient last ω i = .inr (.inr s)) : ω = .inr s := by
  rcases ω with t | (ns | (nj | u))
  · simp [rawObserve] at h
  all_goals
    simp only [rawObserve, extraObserve] at h
    split_ifs at h <;> simp_all

theorem rawObserve_injective (R C : I) (hRC : R ≠ C) (recipient : O R) {M : ℕ}
    (last : Fin M) : Function.Injective (rawObserve R C recipient last) := by
  intro ω η h
  have hR := congrFun h R
  have hC := congrFun h C
  rcases ω with t | (⟨n,s⟩ | (⟨n,j⟩ | ⟨⟩)) <;>
    rcases η with t' | (⟨n',s'⟩ | (⟨n',j'⟩ | ⟨⟩))
  · congr 1
    funext i
    exact Sum.inl.inj (congrFun h i)
  · simp [rawObserve, extraObserve] at hR
  · simp [rawObserve, extraObserve] at hR
  · simp [rawObserve, extraObserve, Ne.symm hRC] at hC
  · simp [rawObserve, extraObserve] at hR
  · have hn : n = n' := by simpa [rawObserve, extraObserve] using hR
    have hs : s.1 = s'.1 := Subtype.ext ((read_original_iff R C recipient last n' s' s.1).mp
      ⟨s.2, (congrFun h s.1).symm.trans (read_at_source R C recipient last n s)⟩)
    rcases s with ⟨si,st⟩
    rcases s' with ⟨si',st'⟩
    dsimp only at hs
    subst si'
    have ht : st = st' := by
      have hh := congrFun h si
      simpa [rawObserve, extraObserve, si.property] using hh
    subst_vars
    rfl
  · exact (pair_not_original R C recipient last n' j' s.1 s.2
      ((congrFun h s.1).symm.trans (read_at_source R C recipient last n s))).elim
  · simp [rawObserve, extraObserve] at hR
  · simp [rawObserve, extraObserve] at hR
  · exact (pair_not_original R C recipient last n j s'.1 s'.2
      ((congrFun h s'.1).trans (read_at_source R C recipient last n' s'))).elim
  · have hn : n = n' := by simpa [rawObserve, extraObserve] using hR
    have hj : j = j' := by simpa [rawObserve, extraObserve, Ne.symm hRC] using hC
    subst_vars
    rfl
  · simp [rawObserve, extraObserve] at hR
  · simp [rawObserve, extraObserve, Ne.symm hRC] at hC
  · simp [rawObserve, extraObserve] at hR
  · simp [rawObserve, extraObserve] at hR
  · rfl

end KM.ManyGateNetwork
