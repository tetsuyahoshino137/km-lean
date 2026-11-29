import Mathlib

/-! Appendix A.1. All norms of state and payoff vectors are Euclidean.
The integer indices of a noise atom record its midpoint in each coordinate. -/

noncomputable section

open scoped BigOperators

namespace KM.V3.Comparison

abbrev Vec (D : Type) := EuclideanSpace ℝ D

abbrev Noise (D : Type) (J : ℕ) := D → Fin J

abbrev History (D : Type) (J k : ℕ) := Fin k → Noise D J

abbrev Rules {D : Type} (P : Set (Vec D)) (N J : ℕ) :=
  (k : Fin N) → History D J k.val → P

def «prefix» {D : Type} {J k n : ℕ} (h : k ≤ n) (ξ : History D J n) :
    History D J k :=
  fun j => ξ ⟨j.val, lt_of_lt_of_le j.isLt h⟩

def gridPoint {D : Type} [Fintype D] {J : ℕ} (v : Noise D J) : Vec D :=
  WithLp.toLp 2 (fun c => (-1 : ℝ) + (2 * ((v c).val : ℝ) + 1) / (J : ℝ))

variable {D U : Type} [Fintype D] [Fintype U]

/-- The recursion in eq:partial_sum. -/
def partialSum {P : Set (Vec D)} {N J : ℕ} (ν : ℝ) (p : Rules P N J) :
    {k : ℕ} → k ≤ N → History D J k → Vec D
  | 0, _, _ => 0
  | k + 1, hk, ξ =>
      let past := «prefix» (Nat.le_succ k) ξ
      partialSum ν p (Nat.le_trans (Nat.le_succ k) hk) past +
        (N : ℝ)⁻¹ • (p ⟨k, hk⟩ past : Vec D) +
        (ν / Real.sqrt N) • gridPoint (ξ (Fin.last k))

/-- Eq:Yk, the uniform mean over the full paths compatible with the given prefix. -/
def conditionalValue {P : Set (Vec D)} {N J k : ℕ}
    (ν : ℝ) (V : Vec D → Vec U) (p : Rules P N J)
    (hk : k ≤ N) (ξ : History D J k) : Vec U := by
  classical
  let paths := Finset.univ.filter (fun ω : History D J N => «prefix» hk ω = ξ)
  exact (paths.card : ℝ)⁻¹ • ∑ ω ∈ paths, V (partialSum ν p (le_refl N) ω)

/-- Eq:Z. -/
def averageRule {P : Set (Vec D)} {N J : ℕ}
    (p : Rules P N J) (ξ : History D J N) : Vec D :=
  (N : ℝ)⁻¹ • ∑ k : Fin N, (p k («prefix» (Nat.le_of_lt k.isLt) ξ) : Vec D)

/-- The terminal identity accompanying eq:Z. -/
def TerminalSumStatement : Prop :=
  ∀ (P : Set (Vec D)) (N J : ℕ), 0 < N → 0 < J →
    ∀ (ν : ℝ) (p : Rules P N J) (ξ : History D J N),
      partialSum ν p (le_refl N) ξ =
        averageRule p ξ + (ν / Real.sqrt N) • ∑ j : Fin N, gridPoint (ξ j)

/-- Eq:response_condition. -/
def responseCondition {P : Set (Vec D)} {N J : ℕ}
    (ν : ℝ) (V : Vec D → Vec U) (f : Vec U → P)
    (p : Rules P N J) (e : ℝ) : Prop :=
  0 ≤ e ∧ ∀ (k : Fin N) (ξ : History D J k.val),
    ‖(p k ξ : Vec D) -
      (f (conditionalValue ν V p (Nat.le_of_lt k.isLt) ξ) : Vec D)‖ ≤ e

/-- The data fixed before the tolerance and the grid size in Lemma A. -/
structure Data (D U : Type) [Fintype D] [Fintype U] where
  stateDim_pos : 0 < Fintype.card D
  valueDim_pos : 0 < Fintype.card U
  P : Set (Vec D)
  bounded_P : Bornology.IsBounded P
  f : Vec U → P
  Lf : ℝ
  Lf_nonneg : 0 ≤ Lf
  lipschitz_f : ∀ y y', ‖(f y : Vec D) - (f y' : Vec D)‖ ≤ Lf * ‖y - y'‖
  V : Vec D → Vec U
  continuous_V : Continuous V
  M : ℝ
  bound_V : ∀ x, ‖V x‖ ≤ M
  ν : ℝ
  ν_pos : 0 < ν
  N : ℕ
  N_pos : 0 < N

/-- Eq:gamma. -/
def gamma (s : Data D U) : ℝ :=
  s.Lf * s.M * Real.sqrt (Fintype.card D) / (s.ν * Real.sqrt s.N)

def gridMean {J : ℕ} (ψ : Noise D J → Vec U) : Vec U := by
  classical
  exact (((J : ℝ) ^ Fintype.card D)⁻¹) • ∑ v : Noise D J, ψ v

/-- Step 1, eq:averaging. -/
def AveragingStatement : Prop :=
  ∀ (N J : ℕ), 0 < N → 0 < J →
    ∀ (ν M η : ℝ), 0 < ν → 0 ≤ M → 0 ≤ η →
    ∀ (m m' : Vec D) (ψ ψ' : Noise D J → Vec U),
      (∀ v, ‖ψ v‖ ≤ M) → (∀ v, ‖ψ' v‖ ≤ M) →
      (∀ v v', ‖(m + (ν / Real.sqrt N) • gridPoint v) -
           (m' + (ν / Real.sqrt N) • gridPoint v')‖ ≤
           2 * ν * Real.sqrt (Fintype.card D) / ((J : ℝ) * Real.sqrt N) →
        ‖ψ v - ψ' v'‖ ≤ η) →
      ‖gridMean ψ - gridMean ψ'‖ ≤
        η + (M * Real.sqrt (Fintype.card D) / (ν / Real.sqrt N)) * ‖m - m'‖

/-- Step 2, (C_k). The two histories are independently quantified. -/
def Ck (s : Data D U) (k : ℕ) (hk : k ≤ s.N) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∃ e : ℝ, 0 < e ∧ ∃ J₀ : ℕ,
    ∀ J : ℕ, J₀ ≤ J → 0 < J →
    ∀ p q : Rules s.P s.N J,
      responseCondition s.ν s.V s.f p e → responseCondition s.ν s.V s.f q e →
      ∀ ξ ζ : History D J k,
        ‖partialSum s.ν p hk ξ - partialSum s.ν q hk ζ‖ < δ →
        ‖conditionalValue s.ν s.V p hk ξ - conditionalValue s.ν s.V q hk ζ‖ < η

def ConditionalControlStatement : Prop :=
  ∀ s : Data D U, gamma s < 1 → ∀ (k : ℕ) (hk : k ≤ s.N), Ck s k hk

/-- Step 3, (F_k). The two rules are evaluated on the same history. -/
def Fk (s : Data D U) (k : ℕ) (hk : k ≤ s.N) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ e : ℝ, 0 < e ∧ ∃ J₀ : ℕ,
    ∀ J : ℕ, J₀ ≤ J → 0 < J →
    ∀ p q : Rules s.P s.N J,
      responseCondition s.ν s.V s.f p e → responseCondition s.ν s.V s.f q e →
      ∀ ξ : History D J k, ‖partialSum s.ν p hk ξ - partialSum s.ν q hk ξ‖ < η

def SameHistoryStatement : Prop :=
  ∀ s : Data D U, gamma s < 1 → ∀ (k : ℕ) (hk : k ≤ s.N), Fk s k hk

/-- Lemma A, with fixed N and simultaneous control over all full sequences. -/
def ComparisonStatement : Prop :=
  ∀ s : Data D U, gamma s < 1 → ∀ τ : ℝ, 0 < τ →
    ∃ e : ℝ, 0 < e ∧ ∃ J₀ : ℕ,
    ∀ J : ℕ, J₀ ≤ J → 0 < J →
    ∀ p q : Rules s.P s.N J,
      responseCondition s.ν s.V s.f p e → responseCondition s.ν s.V s.f q e →
      ∀ ξ : History D J s.N, ‖averageRule p ξ - averageRule q ξ‖ < τ

end KM.V3.Comparison
