import KM.PartB.RankTargets
import KM.PartB.PriorTargets

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

def boundAt {H J : ℕ} (b : ℝ) (σ τ : Policy A H J) (k : ℕ) : Prop :=
  ∀ s t : Word (SigB A J) k, closeB b σ τ s t → tv (mu σ s) (mu τ t) ≤ errB A H J k

def LastSignalStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
  ∀ g : BaseGame I A, g ∉ V3.exceptionalGames →
  ∀ (b : ℝ) (H J : ℕ) [NeZero J] (v : ValidData g H J b) (σ τ : (gameB v).Strategy),
    (gameB v).IsBNE σ → (gameB v).IsBNE τ →
    ∀ s t : Word (SigB A J) H, closeB b (play v σ) (play v τ) s t →
    let u := play v σ
    let w := play v τ
    let p := pDist (Q u s) (Q w t)
    let m := moveB u w s t
    (∀ i, tv (Q u s i) (Q w t i) ≤ loss J m + alphaB A (H+1) J) ∧
    p ≤ 2 * alphaB A (H+1) J ∧
    tv (mu u s) (mu w t) = (∑ c, |diffB u w s t c|) / 2 ∧
    (∑ c, |diffB u w s t c|) / 2 ≤ (Fintype.card I : ℝ) * p ∧
    (Fintype.card I : ℝ) * p ≤ errB A H J H

def StepStatement : Prop :=
  2 ≤ Fintype.card I →
  ∀ (b : ℝ) (H J : ℕ) [NeZero J] (σ τ : Policy A H J) {k : ℕ}, k < H →
    boundAt b σ τ (k+1) →
    ∀ s t : Word (SigB A J) k, closeB b σ τ s t →
    let p := pDist (Q σ s) (Q τ t)
    let m := moveB σ τ s t
    let e := errB A H J (k+1)
    tv (cont σ s) (cont τ t) ≤ loss J m + e ∧
    p ≤ tv (cont σ s) (cont τ t) ∧ p ≤ loss J m + e ∧
    loss J m + e ≤ p / 2 + e ∧ p ≤ 2 * e ∧ loss J m ≤ e ∧
    tv (mu σ s) (mu τ t) ≤ errB A H J k

def ComparisonStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
  ∀ g : BaseGame I A, g ∉ V3.exceptionalGames →
  ∀ (b : ℝ) (H J : ℕ) [NeZero J] (v : ValidData g H J b) (σ τ : (gameB v).Strategy),
    (gameB v).IsBNE σ → (gameB v).IsBNE τ →
    ∀ k, k ≤ H → boundAt b (play v σ) (play v τ) k

def OutcomeBoundStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
  ∀ g : BaseGame I A, g ∉ V3.exceptionalGames →
  ∀ (b : ℝ) (H J : ℕ) [NeZero J] (v : ValidData g H J b) (σ τ : (gameB v).Strategy),
    (gameB v).IsBNE σ → (gameB v).IsBNE τ →
    tv ((gameB v).outcomeMass σ) ((gameB v).outcomeMass τ) ≤ errB A H J 0 + bigOmega A H J b

end KM.PartB
