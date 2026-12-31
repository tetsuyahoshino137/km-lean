import KM.PartB.GridTargets
import KM.PartA.MatchingTargets
import Mathlib.Data.Sym.Card

/-!
# Matching and the last-signal ranking in app:b_comparison

The policy is the restriction of the strategy to sequence types. All comparisons
below are uniform over these policies, without any equilibrium condition.
-/

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- One player and an unordered pair of different actions of that player. -/
abbrev ActionPair (A : I → Type) := Σ i, {q : Sym2 (A i) // ¬ q.IsDiag}

/-- The H of the appendix, as distinct from the word length H = N - 1. -/
def pairCount (A : I → Type) [∀ i, Fintype (A i)] : ℕ :=
  ∑ i, Fintype.card (A i) * (Fintype.card (A i) - 1) / 2

def PairCountStatement : Prop :=
  Fintype.card (ActionPair A) = pairCount A

def alphaB (A : I → Type) [∀ i, Fintype (A i)] (N J : ℕ) : ℝ :=
  (pairCount A : ℝ) * (2 * (dimB A : ℝ) * N + 1) / J

def errB (A : I → Type) [∀ i, Fintype (A i)] (H J k : ℕ) : ℝ :=
  (2 * (Fintype.card I : ℝ)) ^ (H + 1 - k) * alphaB A (H + 1) J

section
variable {H J k : ℕ} (σ τ : Policy A H J) (s t : Word (SigB A J) k)

def diffB (c : ActionProfile I A) : ℝ :=
  jointLaw (Q σ s) c - jointLaw (Q τ t) c

/-- Integer coordinates of the matching shift in units of h. -/
def moveB (c : ActionProfile I A) : ℤ :=
  roundTowardZero (diffB σ τ s t c / mesh (widthB I) J)

/-- The real displacement vector used in the one-norm bound. -/
def displacementB (c : ActionProfile I A) : ℝ :=
  (moveB σ τ s t c : ℝ) * mesh (widthB I) J

end

def closeB {H J k : ℕ} (b : ℝ) (σ τ : Policy A H J) (s t : Word (SigB A J) k) : Prop :=
  ∀ c, |X b σ s c - X b τ t c| ≤ (k : ℝ) * mesh (widthB I) J

/-- B16, eq:a_difference for the cumulative weights of the appendix. -/
def DifferenceStatement : Prop :=
  ∀ (b : ℝ) (H J : ℕ) (σ τ : Policy A H J) {k : ℕ} (s t : Word (SigB A J) k),
    ∀ z u : SigB A J, ∀ c,
      X b σ (extend s z) c - X b τ (extend t u) c =
      X b σ s c - X b τ t c + diffB σ τ s t c + gridB I b (z c) - gridB I b (u c)

/-- B17(i), lem:b_matching_i. -/
def MatchingDistanceStatement : Prop :=
  ∀ (H J : ℕ) [NeZero J] (σ τ : Policy A H J) {k : ℕ} (s t : Word (SigB A J) k), k ≤ H →
    (∑ c, |diffB σ τ s t c|) ≤ 2 * (Fintype.card I : ℝ) * pDist (Q σ s) (Q τ t)

/-- B17(ii), lem:b_matching_ii, for any upper bound r on the old maximum norm. -/
def MatchingShiftStatement : Prop :=
  2 ≤ Fintype.card I →
  ∀ (b : ℝ) (H J : ℕ) [NeZero J] (σ τ : Policy A H J) {k : ℕ} (s t : Word (SigB A J) k), k ≤ H →
  ∀ r : ℝ, (∀ c, |X b σ s c - X b τ t c| ≤ r) →
  ∀ z ∈ matched J (moveB σ τ s t), ∀ c,
    |X b σ (extend s z) c - X b τ (extend t (shift (moveB σ τ s t) z)) c| ≤
      r + mesh (widthB I) J

/-- B17(iii), lem:b_matching_iii including the two intermediate bounds. -/
def MatchingLossStatement : Prop :=
  2 ≤ Fintype.card I →
  ∀ (H J : ℕ) [NeZero J] (σ τ : Policy A H J) {k : ℕ} (s t : Word (SigB A J) k), k ≤ H →
    loss J (moveB σ τ s t) ≤ (∑ c, |displacementB σ τ s t c|) / widthB I ∧
    (∑ c, |displacementB σ τ s t c|) / widthB I ≤ (∑ c, |diffB σ τ s t c|) / widthB I ∧
    (∑ c, |diffB σ τ s t c|) / widthB I ≤ pDist (Q σ s) (Q τ t) / 2

/-- B18, lem:a_averaging on signals indexed by action profiles. -/
def AveragingBStatement {Y : Type} [Fintype Y] : Prop :=
  ∀ (J : ℕ) [NeZero J] (m : ActionProfile I A → ℤ) (f g : SigB A J → Y → ℝ),
    (∀ z, IsProbability (f z)) → (∀ z, IsProbability (g z)) →
    tv (fun y => avg fun z => f z y) (fun y => avg fun z => g z y) ≤
      loss J m + (∑ z ∈ matched J m, tv (f z) (g (shift m z))) / Fintype.card (SigB A J)

def nearB (b : ℝ) (N J : ℕ) (D x : ActionProfile I A → ℝ) : Finset (SigB A J) :=
  Finset.univ.filter fun z =>
    |∑ c, D c * (x c + gridB I b (z c))| ≤ (dimB A : ℝ) * N * mesh (widthB I) J * ‖D‖

/-- B19, eq:b_near_tie for an arbitrary nonzero coefficient vector D. -/
def NearTieStatement : Prop :=
  2 ≤ Fintype.card I → ∀ (b : ℝ) (N J : ℕ) [NeZero J],
    ∀ D : ActionProfile I A → ℝ, D ≠ 0 → ∀ x,
      (nearB b N J D x).card ≤ (2 * dimB A * N + 1) * J ^ (dimB A - 1)

/-- B20, lem:b_ranking. One exceptional subset of matched signals covers all players. -/
def RankingStatement : Prop :=
  2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
  ∀ g : BaseGame I A, g ∉ KM.V3.exceptionalGames →
  ∀ (b : ℝ) (H J : ℕ) [NeZero J] (σ τ : Policy A H J) (s t : Word (SigB A J) H),
    closeB b σ τ s t →
    let m := moveB σ τ s t
    ∃ bad : Finset (SigB A J), bad ⊆ matched J m ∧
      (bad.card : ℝ) ≤ alphaB A (H+1) J * Fintype.card (SigB A J) ∧
      ∀ z ∈ matched J m, z ∉ bad → ∀ i, ∃ a : A i, ∀ a' : A i, a' ≠ a →
        G g i a' (X b σ (extend s z)) < G g i a (X b σ (extend s z)) ∧
        G g i a' (X b τ (extend t (shift m z))) < G g i a (X b τ (extend t (shift m z)))

end KM.PartB
