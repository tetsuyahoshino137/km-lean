import KM.V3.MainTargets

/-! Appendix A.2. Actions are indexed from zero, so cut `l` represents the
first `l.val + 1` actions. The two vector spaces use Euclidean norms. -/

noncomputable section

namespace KM.V3.Geometry

open MeasureTheory
open scoped BigOperators

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

abbrev Cut (A : I → Type) [∀ i, Fintype (A i)] (j : I) := Fin (Fintype.card (A j) - 1)
abbrev Coord (A : I → Type) [∀ i, Fintype (A i)] := Σ j, Cut A j
abbrev PayCoord (A : I → Type) := Σ j, A j
abbrev Opp (A : I → Type) (i : I) := ∀ j : {j : I // j ≠ i}, A j

def enum (j : I) : A j ≃ Fin (Fintype.card (A j)) := Fintype.equivFin (A j)

def first (j : I) (l : Cut A j) (a : A j) : Prop := (enum j a).val ≤ l.val

def cum (j : I) (μ : A j → ℝ) (l : Cut A j) : ℝ := by
  classical
  exact ∑ a, if first j l a then μ a else 0

def P : Set (EuclideanSpace ℝ (Coord A)) :=
  {w | ∃ μ : ∀ j, DiscreteProb (A j), ∀ j l, w ⟨j,l⟩ = cum j (μ j) l}

def mStar : ℕ := Finset.univ.sup (fun i : I => Fintype.card (A i))

def nu (b : ℝ) : ℝ := b ^ 2 / (4 * mStar (A := A) * Real.sqrt (Fintype.card (Coord A)))

def ConstantsStatement (ε ρ b : ℝ) : Prop :=
  0 < b ∧ b < 1 / 2 ∧ (3 * (Fintype.card I : ℝ) + 4) * b < min ε (ρ / 2)

def ChooseConstantsStatement : Prop :=
  ∀ ε ρ : ℝ, 0 < ε → 0 < ρ → ∃ b, ConstantsStatement (I := I) ε ρ b

def insert (i : I) (a : A i) (c : Opp A i) : ActionProfile I A := by
  classical
  exact fun j => if h : j = i then h.symm ▸ a else c ⟨j,h⟩

def score (g : BaseGame I A) (i : I) (q : Opp A i → ℝ) (a : A i) : ℝ := by
  classical
  exact ∑ c, q c * g i (insert i a c)

/-- The q⁰ paragraph, using all opponent profiles and allowing correlated beliefs. -/
def FixedBeliefStatement : Prop :=
  (∀ j, 2 ≤ Fintype.card (A j)) → ∀ g : BaseGame I A,
  g ∉ exceptionalGames (I := I) (A := A) →
  ∃ q : ∀ i, DiscreteProb (Opp A i), ∀ i, Function.Injective (score g i (q i))

def payoffBound (g : BaseGame I A) : ℝ := sSup (Set.range fun p : I × ActionProfile I A => |g p.1 p.2|)

def minGap {B : Type} (v : B → ℝ) : ℝ := sInf {|v a - v a'| | (a : B) (a' : B) (_ : a ≠ a')}

def respLip (b : ℝ) (i : I) (v : A i → ℝ) : ℝ :=
  (Nat.choose (Fintype.card (A i)) 2 : ℝ) * (4 / (b * minGap v))

def fLip (b : ℝ) (v : ∀ i, A i → ℝ) : ℝ :=
  Real.sqrt (Fintype.card (Coord A)) * sSup (Set.range fun i => respLip b i (v i))

def gap {B : Type} (b : ℝ) (v y : B → ℝ) (α : ℝ) : Set ℝ :=
  {s | s ∈ Set.Icc 0 1 ∧ ∃ a a' : B, a ≠ a' ∧ |(y a + b * s * v a) - (y a' + b * s * v a')| ≤ 2 * α}

def GapStatement (b : ℝ) (i : I) (v : A i → ℝ) : Prop :=
  0 < b → 2 ≤ Fintype.card (A i) → Function.Injective v →
  ∀ y : A i → ℝ, ∀ α : ℝ, 0 ≤ α → (volume (gap b v y α)).toReal ≤ respLip b i v * α

def signal {J : ℕ} (s : Fin J) : ℝ := ((s.val : ℝ) + 1 / 2) / J

/-- The manuscript defines the maximizer outside the finite set of payoff ties. -/
def winning (b : ℝ) (i : I) (v y : A i → ℝ) (l : Cut A i) : Set ℝ :=
  {s | s ∈ Set.Icc 0 1 ∧ s ∉ gap b v y 0 ∧ ∃ a : A i, first i l a ∧
    ∀ a' : A i, y a' + b * s * v a' ≤ y a + b * s * v a}

def response (b : ℝ) (i : I) (v y : A i → ℝ) (l : Cut A i) : ℝ :=
  (volume (winning b i v y l)).toReal

def f (b : ℝ) (v : ∀ i, A i → ℝ) (y : EuclideanSpace ℝ (PayCoord A)) :
    EuclideanSpace ℝ (Coord A) :=
  WithLp.toLp 2 fun c => response b c.1 (v c.1) (fun a => y ⟨c.1,a⟩) c.2

def ResponseStatement (b : ℝ) (v : ∀ i, A i → ℝ) : Prop :=
  0 < b → (∀ i, 2 ≤ Fintype.card (A i)) → (∀ i, Function.Injective (v i)) →
  ((∀ i (y y' : A i → ℝ) l, |response b i (v i) y l - response b i (v i) y' l| ≤
    respLip b i (v i) * ‖y - y'‖) ∧
    (Bornology.IsBounded (P (A := A))) ∧ (∀ y, f b v y ∈ P) ∧
    (∀ y y', ‖f b v y - f b v y'‖ ≤ fLip b v * ‖y - y'‖)) ∧
  (∀ i (J : ℕ), 0 < J → ∀ (y : A i → ℝ) (α : ℝ), 0 ≤ α →
    ∀ (μ : Fin J → DiscreteProb (A i)) (e : Fin J → A i → ℝ),
    (∀ s, ‖e s‖ ≤ α) →
    (∀ s a, 0 < μ s a → ∀ c, y c + b * signal s * v i c + e s c ≤
      y a + b * signal s * v i a + e s a) →
    ∀ l, |(∑ s, cum i (μ s) l) / J - response b i (v i) y l| ≤
      respLip b i (v i) * (α + b * ‖v i‖ / (2 * J)))

def theta (b : ℝ) (w : Coord A → ℝ) (j : I) (l : Cut A j) : ℝ :=
  (1 - b) * w ⟨j,l⟩ + b * ((l.val : ℝ) + 1) / Fintype.card (A j)

def thresholdIndex (b : ℝ) (w : Coord A → ℝ) (j : I) (r : ℝ) : ℕ := by
  classical
  let hits := Finset.univ.filter fun l : Cut A j => r ≤ theta b w j l
  exact if h : hits.Nonempty then (hits.min' h).val else Fintype.card (A j) - 1

def phi (b : ℝ) (w : Coord A → ℝ) (j : I) (a : A j) : ℝ :=
  (volume {r : ℝ | r ∈ Set.Icc 0 1 ∧ thresholdIndex b w j r = (enum j a).val}).toReal

def V (g : BaseGame I A) (b : ℝ) (w : EuclideanSpace ℝ (Coord A)) :
    EuclideanSpace ℝ (PayCoord A) := by
  classical
  exact WithLp.toLp 2 fun ⟨i,a⟩ => score g i (fun c => ∏ j, phi b (fun d => w d) j.1 (c j)) a

def vBound (g : BaseGame I A) (b : ℝ) : ℝ := sSup (Set.range fun w => ‖V g b w‖)

def ThresholdStatement (g : BaseGame I A) (b : ℝ) : Prop :=
  (∀ i, 2 ≤ Fintype.card (A i)) → 0 < b → b < 1 / 2 →
  (∀ (w : Coord A → ℝ) (j : I), IsProbability (phi b w j)) ∧
  (∀ (w : Coord A → ℝ) (j : I), (∀ l, theta b w j l ∈ Set.Icc 0 1) → Monotone (theta b w j) →
    ∀ l, cum j (phi b w j) l = theta b w j l) ∧
  (∀ (w w' : Coord A → ℝ) (j : I), tv (phi b w j) (phi b w' j) ≤ (1 - b) * ∑ l : Cut A j, |w ⟨j,l⟩ - w' ⟨j,l⟩|) ∧
  (Continuous (V g b) ∧ (∀ w, ‖V g b w‖ ≤ vBound g b) ∧
    vBound g b ≤ payoffBound g * Real.sqrt (Fintype.card (PayCoord A)))

def SuitableN (L M ν : ℝ) (N : ℕ) : Prop :=
  0 < N ∧ L * M * Real.sqrt (Fintype.card (Coord A)) / (ν * Real.sqrt N) < 1

def ChooseNStatement : Prop :=
  ∀ L M ν : ℝ, 0 < ν → ∃ N, SuitableN (A := A) L M ν N

def W {N J : ℕ} (ξ : Fin N → Coord A → Fin J) (c : Coord A) : ℝ :=
  (∑ k, (2 * signal (ξ k c) - 1)) / Real.sqrt N

def small {N J : ℕ} (b ν : ℝ) (ξ : Fin N → Coord A → Fin J) : Prop :=
  ν * ‖W ξ‖ ≤ b / (4 * mStar (A := A))

def bias {N J : ℕ} (b ν : ℝ) (ξ : Fin N → Coord A → Fin J) (j : I) (l : Cut A j) : ℝ :=
  ((l.val : ℝ) + 1) / Fintype.card (A j) + (1 - b) * ν / b * W ξ ⟨j,l⟩

/-- Cumulative mass after `k` actions, including the endpoints 0 and 1. -/
def biasBoundary {N J : ℕ} (b ν : ℝ) (ξ : Fin N → Coord A → Fin J) (j : I) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if h : k - 1 < Fintype.card (A j) - 1 then bias b ν ξ j ⟨k - 1,h⟩ else 1

def biasMass {N J : ℕ} (b ν : ℝ) (ξ : Fin N → Coord A → Fin J) (j : I) (a : A j) : ℝ :=
  let k := (enum j a).val
  biasBoundary b ν ξ j (k+1) - biasBoundary b ν ξ j k

def largeProbability (b ν : ℝ) (N J : ℕ) : ℝ := by
  classical
  let H := Fin N → Coord A → Fin J
  exact (∑ ξ : H, if small b ν ξ then (0 : ℝ) else 1) / Fintype.card H

def SmallNoiseStatement (b : ℝ) : Prop :=
  (∀ i, 2 ≤ Fintype.card (A i)) → 0 < b → b < 1 / 2 →
  ∀ N J : ℕ, 0 < N → 0 < J →
  (largeProbability (A := A) b (nu (A := A) b) N J ≤ b ^ 2) ∧
  ∀ (ξ : Fin N → Coord A → Fin J), small b (nu (A := A) b) ξ → ∀ j,
    let β := biasMass b (nu (A := A) b) ξ j
    IsProbability β ∧ (∀ a, 0 < β a) ∧
    (∀ l, cum j β l = bias b (nu (A := A) b) ξ j l) ∧
    ∀ μ : A j → ℝ, IsProbability μ →
      (∀ l, cum j μ l = bias b (nu (A := A) b) ξ j l) → μ = β

end KM.V3.Geometry
