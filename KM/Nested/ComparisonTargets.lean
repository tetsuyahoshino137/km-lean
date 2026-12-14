import KM.Nested.Core

/-!
# Targets for the two comparisons in Section 2

The grid translation is completed by a permutation. No estimate for a
matched pair is imposed on a wrapped entry. The strip estimate counts all
cards on the first side, independently of that permutation.
-/

noncomputable section
open Finset Classical
namespace KM.Nested

/-- Signed displacement in grid units, opposite to the change in forecast. -/
def offset (δ h : ℝ) : ℝ :=
  if 0 ≤ δ then -(⌊|δ| / h⌋₊ : ℝ) else (⌊|δ| / h⌋₊ : ℝ)

def ShiftStatement : Prop :=
  ∀ (J : ℕ), 0 < J → ∀ (h : ℝ), 0 < h → ∀ δ : ℝ,
    ∃ (r : Equiv.Perm (Fin J)) (B : Finset (Fin J)),
      B.card ≤ ⌊|δ| / h⌋₊ ∧
      ∀ j ∉ B, ((r j).val : ℝ) = j.val + offset δ h

def GridMatchStatement (D : Type) [Fintype D] : Prop :=
  ∀ (J : ℕ), 0 < J → ∀ (h : ℝ), 0 < h → ∀ δ : D → ℝ,
    ∃ (R : Equiv.Perm (D → Fin J)) (B : Finset (D → Fin J)),
      (B.card : ℝ) / Fintype.card (D → Fin J) ≤ (∑ c, |δ c|) / (J*h) ∧
      ∀ u ∉ B, ∀ c, |δ c + h * (((R u c).val : ℝ) - (u c).val)| < h

/-- Holding every coordinate but one fixed, the slope in grid units
has absolute value Mh, including for a negative row difference. -/
def SliceStatement : Prop :=
  ∀ (J d : ℕ) (x v : ℝ), v ≠ 0 →
    (univ.filter (fun j : Fin J => |x + v * j.val| ≤ d * |v|)).card ≤ 2*d + 1

def strip (D : Type) [Fintype D] (J : ℕ) (y Δ : D → ℝ) (M h : ℝ) :
    Finset (D → Fin J) :=
  univ.filter (fun u => |∑ c : D, (y c + h * (u c).val) * Δ c| ≤ Fintype.card D * M * h)

def StripStatement (D : Type) [Fintype D] : Prop :=
  ∀ (J : ℕ), 0 < J → ∀ (y Δ : D → ℝ) (M h : ℝ), 0 < M → 0 < h →
    (∃ c, |Δ c| = M) →
    ((strip D J y Δ M h).card : ℝ) / Fintype.card (D → Fin J) ≤
      (2 * (Fintype.card D : ℝ) + 1) / J

section Ties
variable {D B : Type} [Fintype D] [Fintype B] [Nonempty D]

def rowDiff (G : B → D → ℝ) (a z : B) (c : D) : ℝ := G a c - G z c

def rowMax (G : B → D → ℝ) (a z : B) : ℝ :=
  univ.sup' univ_nonempty (fun c => |rowDiff G a z c|)

def Near (G : B → D → ℝ) (x : D → ℝ) (h : ℝ) (a z : B) : Prop :=
  |∑ c, x c * rowDiff G a z c| ≤ Fintype.card D * rowMax G a z * h

def SupportStatement (B : Type) [Fintype B] : Prop :=
  ∀ p q : B → ℝ, IsProbability p → IsProbability q → p ≠ q →
    ∃ a z, 0 < p a ∧ 0 < q z ∧ a ≠ z

def TieStatement (D B : Type) [Fintype D] [Nonempty D] : Prop :=
  ∀ (G : B → D → ℝ) (x x' : D → ℝ) (h : ℝ), (∀ c, |x c - x' c| < h) →
    ∀ a z, 0 ≤ ∑ c, x c * rowDiff G a z c → (∑ c, x' c * rowDiff G a z c) ≤ 0 →
    Near G x h a z

def nearCards (G : B → D → ℝ) (J : ℕ) (y : D → ℝ) (h : ℝ) : Finset (D → Fin J) :=
  univ.filter (fun u => ∃ a z, a ≠ z ∧ Near G (fun c => y c + h * (u c).val) h a z)

/-- Union over unordered pairs within one player's action set. -/
def NearCountStatement (D B : Type) [Fintype D] [Nonempty D] [Fintype B] : Prop :=
  ∀ G : B → D → ℝ, (∀ a z, a ≠ z → ∃ c, G a c ≠ G z c) →
    ∀ (J : ℕ), 0 < J → ∀ (y : D → ℝ) (h : ℝ), 0 < h →
    ((nearCards G J y h).card : ℝ) / Fintype.card (D → Fin J) ≤
      (2 * (Fintype.card D : ℝ) + 1) * (Fintype.card B).choose 2 / J

end Ties

def maxPairs {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] : ℕ :=
  univ.sup (fun i => (Fintype.card (A i)).choose 2)

def err {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (J : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 2 * (2 * (Fintype.card (ActionProfile I A) : ℝ) + 1) * maxPairs A / J
  | m+2 => 2 * (2 * (Fintype.card (ActionProfile I A) : ℝ) / J + err A J (m+1))

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [Nonempty I]
variable {N J : ℕ}

def gap (σ τ : Policy A N J) (k : ℕ) (s t : Word A N J) : ℝ :=
  univ.sup' univ_nonempty (fun i => tv (Q σ k s i) (Q τ k t i))

def radius (b : ℝ) (σ τ : Policy A N J) (k : ℕ) (s t : Word A N J) : ℝ :=
  (∑ c, |X b σ k s c - X b τ k t c|) / (2 * Fintype.card I)

def delta (b : ℝ) (σ τ : Policy A N J) (k : ℕ) (s t : Word A N J) (c : ∀ i, A i) : ℝ :=
  (X b τ k t c + P τ k t c) - (X b σ k s c + P σ k s c)

def ProductGapStatement (A : I → Type) [∀ i, Fintype (A i)] : Prop :=
  ∀ {N J : ℕ} [NeZero N] [NeZero J] (σ τ : Policy A N J) (k : ℕ) (s t : Word A N J),
    tv (P σ k s) (P τ k t) ≤ ∑ i, tv (Q σ k s i) (Q τ k t i) ∧
    (∑ i, tv (Q σ k s i) (Q τ k t i)) ≤ Fintype.card I * gap σ τ k s t

def DeltaStatement (A : I → Type) [∀ i, Fintype (A i)] : Prop :=
  ∀ {N J : ℕ} [NeZero N] [NeZero J] (b : ℝ) (σ τ : Policy A N J) (k : ℕ) (s t : Word A N J),
    (∑ c, |delta b σ τ k s t c|) ≤ 2 * Fintype.card I * (radius b σ τ k s t + gap σ τ k s t)

def ConvexStatement (A : I → Type) [∀ i, Fintype (A i)] : Prop :=
  ∀ {N J : ℕ} [NeZero N] [NeZero J] (σ τ : Policy A N J) (k : ℕ), k < N →
    ∀ (s t : Word A N J) (R : Equiv.Perm (Card A J)) i,
      tv (Q σ k s i) (Q τ k t i) ≤ avg (fun u =>
        tv (Q σ (k+1) (child k s u) i) (Q τ (k+1) (child k t (R u)) i))

def PairingStatement (A : I → Type) [∀ i, Fintype (A i)] : Prop :=
  ∀ {N J : ℕ} [NeZero N] [NeZero J] (b : ℝ) (σ τ : Policy A N J) (k : ℕ), k < N →
    ∀ s t : Word A N J, ∃ (R : Equiv.Perm (Card A J)) (B : Finset (Card A J)),
      (B.card : ℝ) / Fintype.card (Card A J) ≤ (radius b σ τ k s t + gap σ τ k s t) / 2 ∧
      ∀ u ∉ B, ∀ c,
        |X b σ (k+1) (child k s u) c - X b τ (k+1) (child k t (R u)) c| < step (Fintype.card I) J

def NewRStatement (A : I → Type) [∀ i, Fintype (A i)] : Prop :=
  ∀ {N J : ℕ} (b : ℝ) (σ τ : Policy A N J) (k : ℕ) (s t : Word A N J),
    (∀ c, |X b σ k s c - X b τ k t c| < step (Fintype.card I) J) →
    radius b σ τ k s t ≤ 2 * Fintype.card (ActionProfile I A) / (J : ℝ)

def LastStatement (A : I → Type) [∀ i, Fintype (A i)] : Prop :=
  ∀ {N J : ℕ} [NeZero N] [NeZero J] (g : BaseGame I A), g ∉ V3.exceptionalGames →
    ∀ (b : ℝ) (σ τ : Policy A N J), Optimal g b σ → Optimal g b τ → ∀ k : ℕ, k+1 = N →
    ∀ s t : Word A N J, gap σ τ k s t ≤ (radius b σ τ k s t + gap σ τ k s t) / 2 +
      (2 * (Fintype.card (ActionProfile I A) : ℝ) + 1) * maxPairs A / J

def StepStatement (A : I → Type) [∀ i, Fintype (A i)] : Prop :=
  ∀ {N J : ℕ} [NeZero N] [NeZero J] (b : ℝ) (σ τ : Policy A N J) (k : ℕ), k+1 < N →
    (∀ s t : Word A N J, gap σ τ (k+1) s t ≤ radius b σ τ (k+1) s t + err A J (N-(k+1))) →
    ∀ s t : Word A N J, gap σ τ k s t ≤ (radius b σ τ k s t + gap σ τ k s t) / 2 +
      2 * Fintype.card (ActionProfile I A) / (J : ℝ) + err A J (N-(k+1))

def BackwardStatement (A : I → Type) [∀ i, Fintype (A i)] : Prop :=
  ∀ {N J : ℕ} [NeZero N] [NeZero J] (g : BaseGame I A), g ∉ V3.exceptionalGames →
    ∀ (b : ℝ) (σ τ : Policy A N J), Optimal g b σ → Optimal g b τ → ∀ k : ℕ, k < N →
    ∀ s t : Word A N J, gap σ τ k s t ≤ radius b σ τ k s t + err A J (N-k)

def ForwardStatement (A : I → Type) [∀ i, Fintype (A i)] : Prop :=
  ∀ {N J : ℕ} [NeZero N] [NeZero J] (g : BaseGame I A), g ∉ V3.exceptionalGames →
    ∀ (b : ℝ) (σ τ : Policy A N J), Optimal g b σ → Optimal g b τ → ∀ k : ℕ, k < N →
    ∀ s : Word A N J, gap σ τ k s s ≤ (2:ℝ)^k * err A J N

end KM.Nested
