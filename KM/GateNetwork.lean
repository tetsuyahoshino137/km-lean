import KM.GateExtension

/-! An actual finite network of clipped affine gates on two existing players.
All original host-type coordinates may be read, with repeated coefficients
aggregated in one state per controller and host type. Every controller/output
pair has one state: the diagonal is internal, earlier outputs are read, and
later pairs have zero read coefficient. The additional zero-coefficient states
are counted in the arbitrarily small auxiliary mass. This module does not
implement own-player probes or the quantile output stage of the actuator. -/
noncomputable section
namespace KM.GateNetwork
open scoped BigOperators
local instance networkPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance networkBoolDecidableEq : DecidableEq Bool := Classical.decEq Bool

abbrev Actions := GateExtension.Actions
abbrev Types (S T : Type) (M : ℕ) : Bool → Type
  | false => S ⊕ Fin M
  | true => T ⊕ Fin M
instance types_fintype {S T : Type} {M : ℕ} [Fintype S] [Fintype T] (i : Bool) :
    Fintype (Types S T M i) := by cases i <;> infer_instance

abbrev Atom (S T : Type) (M : ℕ) :=
  (S × T) ⊕ ((Fin M × T) ⊕ ((Fin M × Fin M) ⊕ Unit))
def readAtom {S T : Type} {M : ℕ} (n : Fin M) (t : T) : Atom S T M :=
  .inr (.inl (n,t))
def pairAtom {S T : Type} {M : ℕ} (n j : Fin M) : Atom S T M :=
  .inr (.inr (.inl (n,j)))
def outputAtom {S T : Type} {M : ℕ} : Atom S T M := .inr (.inr (.inr ()))

def observe {S T : Type} {M : ℕ} (recipient : S) (last : Fin M) :
    Atom S T M → ∀ i, Types S T M i
  | .inl st, false => .inl st.1
  | .inl st, true => .inl st.2
  | .inr (.inl nt), false => .inr nt.1
  | .inr (.inl nt), true => .inl nt.2
  | .inr (.inr (.inl nj)), false => .inr nj.1
  | .inr (.inr (.inl nj)), true => .inr nj.2
  | .inr (.inr (.inr _)), false => .inl recipient
  | .inr (.inr (.inr _)), true => .inr last

theorem observe_injective {S T : Type} {M : ℕ} (recipient : S) (last : Fin M) :
    Function.Injective (observe (T := T) recipient last) := by
  intro x y h
  have hf := congrFun h false
  have ht := congrFun h true
  rcases x with ⟨s,t⟩ | (⟨n,t⟩ | (⟨n,j⟩ | ⟨⟩)) <;>
    rcases y with ⟨s',t'⟩ | (⟨n',t'⟩ | (⟨n',j'⟩ | ⟨⟩)) <;>
    simp_all only [observe, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl] <;> subst_vars <;> rfl

variable {S T A B : Type} {M : ℕ}
  [Fintype S] [Fintype T] [Fintype A] [Fintype B]

/-- Coefficients are data. The order test in `wire` enforces the feedforward
restriction without assuming any incentive or equilibrium conclusion. -/
structure Specification (T B : Type) (M : ℕ) where
  input : Fin M → T → B → ℝ
  bias : Fin M → ℝ
  coefficient : Fin M → Fin M → ℝ

def Specification.wire (N : Specification T B M) (n j : Fin M) : ℝ :=
  if j < n then N.coefficient n j else 0
@[simp] theorem wire_self (N : Specification T B M) (n : Fin M) : N.wire n n = 0 := by
  simp [Specification.wire]

def Specification.affineInput (N : Specification T B M) (x : T → B → ℝ)
    (z : Fin M → ℝ) (n : Fin M) : ℝ :=
  (∑ t, ∑ b, N.input n t b * x t b) + N.bias n + ∑ j, N.wire n j * z j

def auxiliaryCount (T : Type) [Fintype T] (M : ℕ) : ℕ := M * Fintype.card T + M*M

def rawWeight (p : DiscreteProb (S × T)) (r varpi : ℝ) : Atom S T M → ℝ
  | .inl st => p st
  | .inr (.inl _) => r
  | .inr (.inr (.inl _)) => r
  | .inr (.inr (.inr _)) => varpi

def totalWeight (T : Type) [Fintype T] (M : ℕ) (r varpi : ℝ) :=
  1+(auxiliaryCount T M : ℝ)*r+varpi

theorem rawWeight_sum (p : DiscreteProb (S × T)) (r varpi : ℝ) :
    ∑ ω : Atom S T M, rawWeight p r varpi ω = totalWeight T M r varpi := by
  simp only [Fintype.sum_sum_type, rawWeight, DiscreteProb.finite_total,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, nsmul_eq_mul, Nat.cast_mul, Nat.cast_one, one_mul]
  simp only [totalWeight, auxiliaryCount, Nat.cast_add, Nat.cast_mul]
  ring

theorem totalWeight_pos {r varpi : ℝ} (hr : 0 < r) (hv : 0 < varpi) :
    0 < totalWeight T M r varpi := by unfold totalWeight; positivity

def atomPrior (p : DiscreteProb (S × T)) (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi) :
    DiscreteProb (Atom S T M) := NoisePrior.ofFinite
  (fun ω => rawWeight p r varpi ω / totalWeight T M r varpi) (by
    constructor
    · intro ω
      apply div_nonneg _ (totalWeight_pos hr hv).le
      rcases ω with st | (nt | (nj | u))
      · exact p.nonneg st
      all_goals simp only [rawWeight]; positivity
    · rw [← Finset.sum_div, rawWeight_sum]
      exact div_self (ne_of_gt (totalWeight_pos hr hv)))

@[simp] theorem atomPrior_mass (p : DiscreteProb (S × T)) (r varpi : ℝ)
    (hr : 0 < r) (hv : 0 < varpi) (ω : Atom S T M) :
    atomPrior p r varpi hr hv ω = rawWeight p r varpi ω / totalWeight T M r varpi := rfl

theorem observe_reachable (p : DiscreteProb (S × T)) (recipient : S) (last : Fin M)
    (hS : ∀ s, ∃ t, 0 < p (s,t)) (hT : ∀ t, ∃ s, 0 < p (s,t))
    (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi) :
    ∀ i ti, ∃ ω, observe recipient last ω i = ti ∧ 0 < atomPrior p r varpi hr hv ω := by
  intro i ti
  cases i with
  | false =>
    rcases ti with s | n
    · obtain ⟨t, ht⟩ := hS s
      exact ⟨.inl (s,t), rfl, div_pos ht (totalWeight_pos hr hv)⟩
    · exact ⟨pairAtom n n, rfl, div_pos hr (totalWeight_pos hr hv)⟩
  | true =>
    rcases ti with t | n
    · obtain ⟨s, hs⟩ := hT t
      exact ⟨.inl (s,t), rfl, div_pos hs (totalWeight_pos hr hv)⟩
    · exact ⟨pairAtom n n, rfl, div_pos hr (totalWeight_pos hr hv)⟩

def atomPayoff (g : BaseGame Bool (Actions A B)) (N : Specification T B M)
    (Rhigh Rlow : A) (Chigh Clow : B) (r : ℝ) :
    Bool → ActionProfile Bool (Actions A B) → Atom S T M → ℝ
  | false, a, .inl _ => g false a
  | true, a, .inl _ => g true a
  | false, a, .inr (.inl nt) => GateExtension.helperPayoff Rhigh Rlow
      (N.input nt.1 nt.2 (a true)/r) (a false)
  | true, a, .inr (.inl _) => g true a
  | false, a, .inr (.inr (.inl nj)) => GateExtension.helperPayoff Rhigh Rlow
      ((if nj.1 = nj.2 then N.bias nj.1 - (if a true = Chigh then 1 else 0)
        else N.wire nj.1 nj.2 * (if a true = Chigh then 1 else 0))/r) (a false)
  | true, a, .inr (.inr (.inl nj)) =>
      if nj.1 = nj.2 then GateExtension.helperPayoff Chigh Clow
        (((if a false = Rhigh then 1 else 0)-1/2)/r) (a true) else 0
  | false, a, .inr (.inr (.inr _)) => g false a
  | true, _, .inr (.inr (.inr _)) => 0

variable (p : DiscreteProb (S × T)) (recipient : S) (last : Fin M)
  (hS : ∀ s, ∃ t, 0 < p (s,t)) (hT : ∀ t, ∃ s, 0 < p (s,t))
  (g : BaseGame Bool (Actions A B)) (N : Specification T B M)
  (Rhigh Rlow : A) (Chigh Clow : B) (r varpi : ℝ) (hr : 0 < r) (hv : 0 < varpi)

def game : Elaboration Bool (Actions A B) := FiniteStateBuilder.build
  (atomPrior p r varpi hr hv) (observe recipient last)
  (observe_reachable p recipient last hS hT r varpi hr hv)
  (atomPayoff g N Rhigh Rlow Chigh Clow r)

theorem game_finite : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).IsFinite :=
  fun i => by change Finite (Types S T M i); infer_instance

theorem original_normal (i : Bool) (ti : match i with | false => S | true => T) :
    (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).IsNormal g i
      (by cases i <;> exact .inl ti) := by
  apply (FiniteStateBuilder.build_normal_iff _ _ _ _ (observe_injective recipient last) g i _).mpr
  intro ω hω _ a
  cases i <;> rcases ω with st | (nt | (nj | u)) <;>
    simp_all [observe, atomPayoff]

theorem payoff_at_atom (i : Bool) (a : ActionProfile Bool (Actions A B)) (ω : Atom S T M) :
    (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).payoff i a
      (observe recipient last ω) = atomPayoff g N Rhigh Rlow Chigh Clow r i a ω :=
  FiniteStateBuilder.atomPayoff_at_atom (observe recipient last)
    (observe_injective recipient last) (atomPayoff g N Rhigh Rlow Chigh Clow r) i a ω

theorem prior_at_atom (ω : Atom S T M) :
    (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).prior
      (observe recipient last ω) = rawWeight p r varpi ω / totalWeight T M r varpi :=
  FiniteStateBuilder.build_prior_at_atom (atomPrior p r varpi hr hv)
    (observe recipient last) (observe_reachable p recipient last hS hT r varpi hr hv)
    (atomPayoff g N Rhigh Rlow Chigh Clow r) (observe_injective recipient last) ω

theorem game_bne_exists :
    ∃ σ : (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).Strategy,
      (game p recipient last hS hT g N Rhigh Rlow Chigh Clow r varpi hr hv).IsBNE σ := by
  letI : ∀ i, Nonempty (Actions A B i) := fun i => by
    cases i
    · exact ⟨Rhigh⟩
    · exact ⟨Chigh⟩
  exact FiniteStateBuilder.build_bne_exists _ _ _ _

end KM.GateNetwork
