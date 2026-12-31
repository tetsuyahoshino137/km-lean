import KM.PartA.MainTargets

noncomputable section
open Classical
namespace KM.PartA

abbrev Word (Z : Type) (k : ℕ) := Fin k → Z

def pref {Z : Type} {k H : ℕ} (s : Word Z H) (hk : k ≤ H) : Word Z k :=
  fun j => s (Fin.castLE hk j)

def extend {Z : Type} {k : ℕ} (s : Word Z k) (z : Z) : Word Z (k+1) :=
  Fin.snoc s z

def avg {Y : Type} [Fintype Y] (f : Y → ℝ) := (∑ y, f y) / (Fintype.card Y : ℝ)

variable {I : Type}
abbrev Obs (Z : Type) (H : ℕ) (V : I → Type) (i : I) := Word Z H × V i
abbrev Sig (A : I → Type) (J : ℕ) := (Σ i, A i) → Fin J
abbrev Priv (A : I → Type) (J : ℕ) (i : I) := A i → Fin J

def dimA (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] : ℕ := ∑ i, Fintype.card (A i)
def mesh (W : ℝ) (J : ℕ) := W / J
def grid (W : ℝ) {J : ℕ} (r : Fin J) := -W/2 + ((r.val : ℝ) + 1/2) * mesh W J

/-- P1. Midpoints, reflection and the number of independent coordinates. -/
def GridStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (W : ℝ) (J : ℕ) : Prop :=
  0 < W → 0 < J →
  Fintype.card (Σ i, A i) = dimA A ∧ Fintype.card (Sig A J) = J ^ dimA A ∧
  0 < mesh W J ∧
  (∀ r : Fin J, |grid W r| ≤ W/2) ∧
  (∀ r : Fin J, grid W r.rev = -grid W r) ∧
  avg (fun r : Fin J => grid W r) = 0

variable {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- Opponents' independent play in the original game. -/
def F (E : Elaboration I A) (g : BaseGame I A) (q : ∀ i, A i → ℝ) (d : Σ i, A i) : ℝ :=
  ∑ a : E.OpponentAction d.1, (∏ j : {j : I // j ≠ d.1}, q j (a j)) *
    g d.1 (E.insertAction d.1 d.2 a)

end KM.PartA
