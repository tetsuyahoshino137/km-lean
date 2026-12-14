import KM.Nested.Core

/-!
# Uniform shared-prefix experiment

The sampling law acts on test functions, so repeated profiles contribute
additively. Dummy coordinates allow all lists to have a common length.
The suffix and prefix targets eliminate them in (38) and (58).
-/
noncomputable section
namespace KM.Nested
open Classical

variable {I : Type} {A : I → Type} {N J : ℕ}
variable [Fintype I] [∀ i, Fintype (A i)]

def drawK (k : Fin N) (f : (I → Word A N J) → ℝ) : ℝ :=
  avg fun s : Word A N J =>
    avg fun w : I → Word A N J => f (fun i => splice k.val s (w i))

def fillSuffix (k : ℕ) (s : Word A N J) (t : Fin (N-k) → Card A J) : Word A N J :=
  fun l => if h : l.val < k then s l else t ⟨l.val - k, by omega⟩

def pad [NeZero J] (N : ℕ) {k : ℕ} (s : Fin k → Card A J) : Word A N J :=
  fun l => if h : l.val < k then s ⟨l.val, h⟩ else fun _ => 0

abbrev Opp (A : I → Type) (i : I) := ∀ j : {j : I // j ≠ i}, A j.val

/-- Test the entire opponents' joint law; indicators give its coordinates. -/
def oppTest (σ : Policy A N J) (i : I) (w : Word A N J)
    (f : Opp A i → ℝ) (x : I → Word A N J) : ℝ :=
  if x i = w then ∑ a : Opp A i, (∏ j, σ j.val (x j.val) (a j)) * f a else 0

variable (A) (N J)

def DeckStatement : Prop :=
  Fintype.card (Card A J) = J ^ Fintype.card (ActionProfile I A) ∧
  Fintype.card (Word A N J) = Fintype.card (Card A J) ^ N

def SuffixStatement [NeZero J] : Prop :=
  ∀ (k : ℕ), k ≤ N → ∀ (s : Word A N J) (f : Word A N J → ℝ),
    avg (fun t => f (splice k s t)) = avg (fun t => f (fillSuffix k s t))

def QProbStatement [NeZero J] : Prop :=
  ∀ (σ : Policy A N J) (k : ℕ) (s : Word A N J) (i : I), IsProbability (Q σ k s i)

def QTerminalStatement [NeZero J] : Prop :=
  ∀ (σ : Policy A N J) (s : Word A N J) (i : I) (a : A i), Q σ N s i a = σ i s a

def QChildStatement [NeZero J] : Prop :=
  ∀ (σ : Policy A N J) (k : ℕ), k < N →
    ∀ (s : Word A N J) (i : I) (a : A i),
      Q σ k s i a = avg (fun u => Q σ (k+1) (child k s u) i a)

def XZeroStatement : Prop :=
  ∀ (b : ℝ) (σ : Policy A N J) (s : Word A N J) (c : ∀ i, A i), X b σ 0 s c = 0

def XChildStatement : Prop :=
  ∀ (b : ℝ) (σ : Policy A N J) (k : ℕ), k < N →
    ∀ (s : Word A N J) (u : Card A J) (c : ∀ i, A i),
      X b σ (k+1) (child k s u) c = X b σ k s c + P σ k s c + shock b u c

def XFinalStatement : Prop :=
  ∀ (b : ℝ) (σ : Policy A N J) (w : Word A N J) (c : ∀ i, A i),
    X b σ N w c / N = avg (fun k : Fin N => P σ k.val w c) + v b w c

def DrawConstStatement [NeZero N] [NeZero J] : Prop :=
  ∀ a : ℝ, draw (fun _ : I → Word A N J => a) = a

def MarginalKStatement [NeZero J] : Prop :=
  ∀ (k : Fin N) (i : I) (f : Word A N J → ℝ), drawK k (fun x => f (x i)) = avg f

def MarginalStatement [NeZero N] [NeZero J] : Prop :=
  ∀ (i : I) (f : Word A N J → ℝ), draw (fun x => f (x i)) = avg f

def WeightStatement [NeZero N] [NeZero J] : Prop :=
  ∀ (i : I) (w : Word A N J), draw (fun x => if x i = w then 1 else 0) = z A N J

def OpponentsKStatement [NeZero J] : Prop :=
  ∀ (k : Fin N) (σ : Policy A N J) (i : I) (w : Word A N J) (f : Opp A i → ℝ),
    drawK k (oppTest σ i w f) =
      z A N J * ∑ c, P σ k.val w c * f (fun j => c j.val)

def OpponentsStatement [NeZero J] : Prop :=
  ∀ (σ : Policy A N J) (i : I) (w : Word A N J) (f : Opp A i → ℝ),
    draw (fun x => if x i = w then ∑ a : Opp A i, (∏ j, σ j.val (x j.val) (a j)) * f a else 0) =
      z A N J * avg (fun k : Fin N => ∑ c, P σ k.val w c * f (fun j => c j.val))

def ProductStatement : Prop :=
  ∀ (σ : Policy A N J) (k : ℕ) (s : Word A N J) (a : ∀ i, A i),
    avg (fun w : I → Word A N J => ∏ i, σ i (splice k s (w i)) (a i)) = P σ k s a

def PrefixLawStatement [NeZero J] : Prop :=
  ∀ (σ : Policy A N J) (a : ∀ i, A i),
    nu σ a = avg (fun k : Fin N => avg (fun s : Fin k.val → Card A J =>
      P σ k.val (pad N s) a))

def NuStatement [NeZero J] : Prop :=
  ∀ (σ : Policy A N J) (a : ∀ i, A i),
    nu σ a = avg (fun k : Fin N => avg (fun s : Word A N J => P σ k.val s a))

end KM.Nested
