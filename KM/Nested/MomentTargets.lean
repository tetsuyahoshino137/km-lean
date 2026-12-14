import KM.Nested.Core

/-! Centering, variance of the empirical mean and the list-draw union bound. -/
noncomputable section
open Classical
namespace KM.Nested

def GridMeanStatement : Prop :=
  ∀ n J : ℕ, 0 < J → ∀ b : ℝ, avg (grid n b (J := J)) = b

def GridVarianceStatement : Prop :=
  ∀ n J : ℕ, 0 < J → ∀ b : ℝ,
    avg (fun j : Fin J => (grid n b j - b)^2) ≤ 4 * (n : ℝ)^2

variable {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]

def MomentStatement : Prop :=
  ∀ N J : ℕ, 0 < N → 0 < J → ∀ (b : ℝ) (c : ActionProfile I A),
    avg (fun w : Word A N J => (v b w c - b)^2) ≤ 4 * (Fintype.card I : ℝ)^2 / N

def ChebyshevStatement : Prop :=
  ∀ N J : ℕ, 0 < N → 0 < J → ∀ b : ℝ, 0 < b → ∀ c : ActionProfile I A,
    avg (fun w : Word A N J => if 0 ≤ v b w c ∧ v b w c ≤ 2*b then 0 else 1) ≤
      4 * (Fintype.card I : ℝ)^2 / (N * b^2)

def risk (b : ℝ) : ℝ := (Fintype.card I : ℝ) * Fintype.card (ActionProfile I A) * b

def Concentrated (I : Type) [Fintype I] (b : ℝ) (N : ℕ) : Prop :=
  4 * (Fintype.card I : ℝ)^2 / (N * b^2) ≤ b

def IrregularStatement : Prop :=
  ∀ N J : ℕ, 0 < N → 0 < J → ∀ b : ℝ, 0 < b → Concentrated I b N →
    draw (fun x : I → Word A N J => if ∀ i, Regular b (x i) then 0 else 1) ≤ risk A b

end KM.Nested
