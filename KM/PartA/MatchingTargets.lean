import KM.PartA.GridTargets
import KM.ProductTV

/-! Signal shifts, the exceptional fraction, and the comparison estimates. -/
noncomputable section
open Classical
namespace KM.PartA

section Translation

variable {D Y : Type} [Fintype D] [Fintype Y]

open scoped Fin.CommRing in
/-- A shift measured in integral grid steps. On the matched set there is no
wraparound. On its complement the cyclic shift completes the permutation. -/
def shift {J : ℕ} [NeZero J] (m : D → ℤ) (z : D → Fin J) : D → Fin J :=
  fun d => z d + (m d : Fin J)

def matched (J : ℕ) (m : D → ℤ) : Finset (D → Fin J) :=
  Finset.univ.filter fun z => ∀ d, 0 ≤ (z d).val + m d ∧ (z d).val + m d < (J : ℤ)

def loss (J : ℕ) (m : D → ℤ) : ℝ :=
  1 - ((matched J m).card : ℝ) / Fintype.card (D → Fin J)

/-- P15, lem:a_averaging. Neither grid origin nor spacing enters the bound. -/
def averagingStatement : Prop :=
  ∀ (J : ℕ) [NeZero J] (m : D → ℤ) (f f' : (D → Fin J) → Y → ℝ),
    (∀ z, IsProbability (f z)) → (∀ z, IsProbability (f' z)) →
    tv (fun y => avg fun z => f z y) (fun y => avg fun z => f' z y) ≤
      loss J m + (∑ z ∈ matched J m, tv (f z) (f' (shift m z))) / Fintype.card (D → Fin J)

end Translation

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

def spread (g : BaseGame I A) : ℝ :=
  ⨆ i, ((⨆ a, g i a) - (⨅ a, g i a))

def width (g : BaseGame I A) : ℝ :=
  2 * (dimA A : ℝ) * max 1 (((Fintype.card I : ℝ) - 1) * spread g)

/-- P13, sec:a_comparison. The chosen width is positive and covers the shift estimate. -/
def widthStatement : Prop :=
  ∀ g : BaseGame I A, 2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
    0 < width g ∧ 2 * (dimA A : ℝ) * (((Fintype.card I : ℝ) - 1) * spread g) ≤ width g

def pDist (q q' : ∀ i, A i → ℝ) : ℝ := ⨆ i, tv (q i) (q' i)

def delta (E : Elaboration I A) (g : BaseGame I A) (q q' : ∀ i, A i → ℝ)
    (d : Σ i, A i) : ℝ := F E g q d - F E g q' d

def roundTowardZero (r : ℝ) : ℤ := if r < 0 then ⌈r⌉ else ⌊r⌋

def move (E : Elaboration I A) (g : BaseGame I A) (J : ℕ)
    (q q' : ∀ i, A i → ℝ) (d : Σ i, A i) : ℤ :=
  roundTowardZero (delta E g q q' d / mesh (width g) J)

/-- P14, lem:a_matching. The one-step estimate is stated for arbitrary
cumulative vectors and arbitrary profiles of mixed actions. -/
def matchingStatement : Prop :=
  ∀ (E : Elaboration I A) (g : BaseGame I A) (J : ℕ) [NeZero J],
    2 ≤ Fintype.card I → (∀ i, 2 ≤ Fintype.card (A i)) →
    ∀ (q q' : ∀ i, A i → ℝ), (∀ i, IsProbability (q i)) → (∀ i, IsProbability (q' i)) →
    (∀ d, |delta E g q q' d| ≤ ((Fintype.card I : ℝ) - 1) * spread g * pDist q q') ∧
    tv (jointLaw q) (jointLaw q') ≤ (Fintype.card I : ℝ) * pDist q q' ∧
    (∀ (x x' : (Σ i, A i) → ℝ) (r : ℝ), (∀ d, |x d - x' d| ≤ r) →
      ∀ z ∈ matched J (move E g J q q'), ∀ d,
        |x d + F E g q d + grid (width g) (z d) -
          (x' d + F E g q' d + grid (width g) (shift (move E g J q q') z d))| ≤
          r + mesh (width g) J) ∧
    loss J (move E g J q q') ≤ pDist q q' / 2

/-- A gap strictly above the threshold, including the uniqueness condition. -/
def HasGap {B : Type} (f : B → ℝ) (r : ℝ) : Prop :=
  ∃ a, ∀ b, b ≠ a → f b + r < f a

def nearTies (W : ℝ) (N J : ℕ) (x : (Σ i, A i) → ℝ) : Finset (Sig A J) :=
  Finset.univ.filter fun z => ∃ i,
    ¬HasGap (fun b => x ⟨i,b⟩ + grid W (z ⟨i,b⟩)) (2 * (N : ℝ) * mesh W J)

def alpha (A : I → Type) [∀ i, Fintype (A i)] (N J : ℕ) : ℝ :=
  (dimA A : ℝ) * (2 * (N : ℝ) + 1) / J

/-- P16, eq:a_near_tie. The vector before drawing the last signal is arbitrary. -/
def nearTieStatement : Prop :=
  ∀ (W : ℝ) (N J : ℕ) [NeZero J], 0 < W → (∀ i, 2 ≤ Fintype.card (A i)) →
    ∀ x : (Σ i, A i) → ℝ, ((nearTies W N J x).card : ℝ) / Fintype.card (Sig A J) ≤
      alpha A N J

end KM.PartA
