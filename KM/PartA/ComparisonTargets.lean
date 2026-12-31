import KM.PartA.BeliefTargets
import KM.PartA.MatchingTargets

noncomputable section
open Classical
namespace KM.PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
variable {g : BaseGame I A} {H J k : ℕ}

def errA (A : I → Type) [∀ i, Fintype (A i)] (H J k : ℕ) : ℝ :=
  (2 * (Fintype.card I : ℝ)) ^ (H+1-k) * alpha A (H+1) J

section
variable (v : ValidData g (width g) H J)
variable (σ τ : (gameA g (width g) H J v).Strategy)
variable (s t : Word (Sig A J) k)

def translation := move (gameA g (width g) H J v) g J (Q σ s) (Q τ t)
def closeX : Prop := ∀ d, |X v σ s d - X v τ t d| ≤ (k : ℝ) * mesh (width g) J

def comparedAt (k : ℕ) : Prop :=
  ∀ s t : Word (Sig A J) k, closeX v σ τ s t → tv (mu σ s) (mu τ t) ≤ errA A H J k

end

/-- P14 specialized to arbitrary strategy profiles and arbitrary words. -/
def WordMatchingStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
  ∀ (g : BaseGame I A) (H J : ℕ) [NeZero J] (v : ValidData g (width g) H J),
    let E := gameA g (width g) H J v
    ∀ (σ τ : E.Strategy) {k : ℕ} (s t : Word (Sig A J) k), k ≤ H →
      let p := pDist (Q σ s) (Q τ t)
      let m := translation v σ τ s t
      (∀ d, |delta E g (Q σ s) (Q τ t) d| ≤ ((Fintype.card I : ℝ)-1) * spread g * p) ∧
      tv (jointLaw (Q σ s)) (jointLaw (Q τ t)) ≤ (Fintype.card I : ℝ) * p ∧
      (∀ r : ℝ, (∀ d, |X v σ s d - X v τ t d| ≤ r) →
        ∀ z ∈ matched J m, ∀ d,
          |X v σ (extend s z) d - X v τ (extend t (shift m z)) d| ≤ r + mesh (width g) J) ∧
      loss J m ≤ p / 2

/-- P17. The last step is the only use of optimality. -/
def SameActionStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
  ∀ (g : BaseGame I A) (H J : ℕ) [NeZero J] (v : ValidData g (width g) H J),
    let E := gameA g (width g) H J v
    ∀ (σ τ : E.Strategy), E.IsBNE σ → E.IsBNE τ →
    ∀ s t : Word (Sig A J) H, closeX v σ τ s t →
    let m := translation v σ τ s t
    ∀ z ∈ matched J m, ∀ i, HasGap (fun b => X v σ (extend s z) ⟨i,b⟩)
          (2 * ((H+1 : ℕ) : ℝ) * mesh (width g) J) →
      ∃ b, σ i (observed (extend s z) i) b = 1 ∧
           τ i (observed (extend t (shift m z)) i) b = 1

/-- P18. No link is required between the two words, including their prefixes. -/
def ComparisonStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
  ∀ (g : BaseGame I A) (H J : ℕ) [NeZero J] (v : ValidData g (width g) H J),
    let E := gameA g (width g) H J v
    ∀ (σ τ : E.Strategy), E.IsBNE σ → E.IsBNE τ →
    ∀ k, k ≤ H → comparedAt v σ τ k

/-- P19, base case, including the bound on the maximal marginal distance. -/
def LastWordStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
  ∀ (g : BaseGame I A) (H J : ℕ) [NeZero J] (v : ValidData g (width g) H J),
    let E := gameA g (width g) H J v
    ∀ (σ τ : E.Strategy), E.IsBNE σ → E.IsBNE τ →
    ∀ s t : Word (Sig A J) H, closeX v σ τ s t →
    let p := pDist (Q σ s) (Q τ t)
    let m := translation v σ τ s t
    p ≤ loss J m + alpha A (H+1) J ∧ p ≤ 2 * alpha A (H+1) J ∧
    tv (mu σ s) (mu τ t) ≤ errA A H J H

/-- P19, eq:a_continuation and eq:a_p_bound, and the resulting comparison. -/
def StepStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
  ∀ (g : BaseGame I A) (H J : ℕ) [NeZero J] (v : ValidData g (width g) H J),
    let E := gameA g (width g) H J v
    ∀ (σ τ : E.Strategy) {k : ℕ}, k < H → comparedAt v σ τ (k+1) →
    ∀ s t : Word (Sig A J) k, closeX v σ τ s t →
    let p := pDist (Q σ s) (Q τ t)
    let m := translation v σ τ s t
    let e := errA A H J (k+1)
    tv (cont σ s) (cont τ t) ≤ loss J m + e ∧
    p ≤ tv (cont σ s) (cont τ t) ∧ p ≤ loss J m + e ∧
    loss J m + e ≤ p / 2 + e ∧ p ≤ 2 * e ∧ loss J m ≤ e ∧
    tv (mu σ s) (mu τ t) ≤ errA A H J k

/-- P20, eq:a_target. -/
def OutcomeBoundStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
  ∀ (g : BaseGame I A) (H J : ℕ) [NeZero J] (v : ValidData g (width g) H J),
    let E := gameA g (width g) H J v
    ∀ (σ τ : E.Strategy), E.IsBNE σ → E.IsBNE τ →
      tv (E.outcomeMass σ) (E.outcomeMass τ) ≤
        (2 * (Fintype.card I : ℝ)) ^ (H+1) * alpha A (H+1) J

end KM.PartA
