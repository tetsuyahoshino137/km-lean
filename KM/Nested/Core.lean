import KM.V3.MainTargets
import KM.ProductTV
import KM.V3.ProductMarginal

/-! Full words represent prefixes. At depth k only the first k slots are read.
The unused slots in the independent draws are integrated out. -/
noncomputable section
namespace KM.Nested
open Classical

def avg {B : Type} [Fintype B] (f : B → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card B

variable {I : Type} (A : I → Type)
abbrev Card (J : ℕ) := (∀ i, A i) → Fin J
abbrev Word (N J : ℕ) := Fin N → Card A J
abbrev Policy (N J : ℕ) := ∀ i, Word A N J → DiscreteProb (A i)

variable {A} {N J : ℕ}
def splice (k : ℕ) (s w : Word A N J) : Word A N J :=
  fun l => if l.val < k then s l else w l

def child (k : ℕ) (s : Word A N J) (u : Card A J) : Word A N J :=
  fun l => if l.val = k then u else s l

variable [Fintype I] [∀ i, Fintype (A i)]

def step (n J : ℕ) : ℝ := 4 * (n : ℝ) / J
def grid (n : ℕ) (b : ℝ) (j : Fin J) : ℝ :=
  b - 2 * n + (j.val + (1:ℝ)/2) * step n J

def shock (b : ℝ) (u : Card A J) (c : ∀ i, A i) : ℝ :=
  grid (Fintype.card I) b (u c)

def v (b : ℝ) (w : Word A N J) (c : ∀ i, A i) : ℝ :=
  avg fun l => shock b (w l) c

def Regular (b : ℝ) (w : Word A N J) : Prop :=
  ∀ c, 0 ≤ v b w c ∧ v b w c ≤ 2 * b

def V (g : BaseGame I A) (i : I) (a : A i) (y : (∀ i, A i) → ℝ) : ℝ :=
  ∑ c, y c * g i (Function.update c i a)

def Q (σ : Policy A N J) (k : ℕ) (s : Word A N J) (i : I) (a : A i) : ℝ :=
  avg fun w => σ i (splice k s w) a

def P (σ : Policy A N J) (k : ℕ) (s : Word A N J) : (∀ i, A i) → ℝ :=
  jointLaw (Q σ k s)

def X (b : ℝ) (σ : Policy A N J) (k : ℕ) (s : Word A N J) (c : ∀ i, A i) : ℝ :=
  ∑ l : Fin N, if l.val < k then P σ l.val s c + shock b (s l) c else 0

def Optimal (g : BaseGame I A) (b : ℝ) (σ : Policy A N J) : Prop :=
  ∀ i w a, 0 < σ i w a → ∀ a', V g i a' (X b σ N w) ≤ V g i a (X b σ N w)

def z (A : I → Type) [∀ i, Fintype (A i)] (N J : ℕ) : ℝ :=
  (Fintype.card (Word A N J) : ℝ)⁻¹

def draw (f : (I → Word A N J) → ℝ) : ℝ :=
  avg fun k : Fin N => avg fun s : Word A N J =>
    avg fun w : I → Word A N J => f (fun i => splice k.val s (w i))

def nu (σ : Policy A N J) (a : ∀ i, A i) : ℝ :=
  draw (fun w => ∏ i, σ i (w i) (a i))

end KM.Nested
