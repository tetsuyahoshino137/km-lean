import KM.PartA.GridTargets
import KM.ProductTV

/-!
The experiment, independent of payoffs.  H = N - 1.  A draw is recorded as
(L, r, t), where r is the length-L common word and t is the profile of
observations, with each observation retaining that common prefix.
-/

noncomputable section
open Classical
namespace KM.PartA

variable {I : Type} [Fintype I] {Z U : Type} [Fintype Z] [Fintype U]
variable {H k : ℕ} {V : I → Type} [∀ i, Fintype (V i)]
variable {A : I → Type} [∀ i, Fintype (A i)]

/-- Point mass under a uniform draw of a suffix and a private entry. -/
def fiberWeight (s : Word Z k) (t : Word Z H × U) : ℝ :=
  if h : k ≤ H then
    if pref t.1 h = s then (1 : ℝ) / Fintype.card (Word Z (H-k) × U) else 0
  else 0

/-- The draw of the type profile at the indicated length. -/
def rawGiven (Z : Type) [Fintype Z] (H : ℕ) (V : I → Type) [∀ i, Fintype (V i)]
    (l : Fin (H+1)) (t : ∀ i, Obs Z H V i) : ℝ :=
  avg (fun r : Word Z l.val => ∏ i, fiberWeight r (t i))

def rawPrior (Z : Type) [Fintype Z] (H : ℕ) (V : I → Type) [∀ i, Fintype (V i)]
    (t : ∀ i, Obs Z H V i) : ℝ :=
  avg (fun l : Fin (H+1) => rawGiven Z H V l t)

/-- The joint mass at (l,r,t), before forgetting the unobserved length and word. -/
def drawMass (l : Fin (H+1)) (r : Word Z l.val) (t : ∀ i, Obs Z H V i) : ℝ :=
  (∏ i, fiberWeight r (t i)) / Fintype.card (Word Z l.val) / Fintype.card (Fin (H+1))

def lengthMass (Z : Type) [Fintype Z] (H : ℕ) (V : I → Type) [∀ i, Fintype (V i)]
    (l : Fin (H+1)) : ℝ :=
  ∑ t : ∀ i, Obs Z H V i, ∑ r : Word Z l.val, drawMass l r t

/-- P2. Normalization, disintegration, and uniformity of the length. -/
def experimentStatement (Z : Type) [Fintype Z] [Nonempty Z] (H : ℕ)
    (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] : Prop :=
  IsProbability (rawPrior Z H V) ∧
  (∀ t, rawPrior Z H V t = ∑ l : Fin (H+1), ∑ r : Word Z l.val, drawMass l r t) ∧
  (∀ l, IsProbability (rawGiven Z H V l)) ∧
  (∀ l, lengthMass Z H V l = (1 : ℝ) / (H+1 : ℕ)) ∧
  (∀ l t, (∑ r : Word Z l.val, drawMass l r t) / lengthMass Z H V l = rawGiven Z H V l t)

/-- P3. Both assertions conditional on the length. The joint probability
of the common word and the exact observations factors into the uniform
common-word mass and one independent uniform suffix mass for each player.
In particular, an incompatible observation has probability zero. -/
def conditionalTypesStatement (Z : Type) [Fintype Z] [Nonempty Z] (H : ℕ)
    (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] : Prop :=
  (∀ l i (u : Obs Z H V i),
    (∑ t, if t i = u then rawGiven Z H V l t else 0) = (1 : ℝ) / Fintype.card (Obs Z H V i)) ∧
  (∀ (l : Fin (H+1)) (r : Word Z l.val) (t : ∀ i, Obs Z H V i),
    drawMass l r t / lengthMass Z H V l =
      (∏ i, if pref (t i).1 (Nat.le_of_lt_succ l.isLt) = r then
        (1 : ℝ) / Fintype.card (Word Z (H - l.val) × V i) else 0) / Fintype.card (Word Z l.val)) ∧
  (∀ i (u : Obs Z H V i),
    (∑ t, if t i = u then rawPrior Z H V t else 0) = (1 : ℝ) / Fintype.card (Obs Z H V i))

/-- P7. Uniform average over all types extending the given word. -/
def Q (σ : ∀ i, Obs Z H V i → DiscreteProb (A i)) (s : Word Z k) (i : I) (a : A i) : ℝ :=
  ∑ t, fiberWeight s t * σ i t a

/-- P11. Event C_s, with the common word r in place of the first player's word. -/
def shares (s : Word Z k) {l : ℕ} (r : Word Z l) : Prop :=
  ∃ h : k ≤ l, pref r h = s

/-- Probability of C_s, using just the draws of L and the common word. -/
def sharedProb (H : ℕ) (s : Word Z k) : ℝ :=
  avg fun l : Fin (H+1) => avg fun r : Word Z l.val => if shares s r then 1 else 0

/-- The probability of C_s jointly with the indicated action profile. -/
def sharedJoint (σ : ∀ i, Obs Z H V i → DiscreteProb (A i)) (s : Word Z k)
    (a : ActionProfile I A) : ℝ :=
  avg fun l : Fin (H+1) => avg fun r : Word Z l.val =>
    if shares s r then
      ∑ t : ∀ i, Obs Z H V i, (∏ i, fiberWeight r (t i)) * ∏ i, σ i (t i) (a i)
    else 0

/-- Conditional distribution from the experiment. -/
def mu (σ : ∀ i, Obs Z H V i → DiscreteProb (A i)) (s : Word Z k) (a : ActionProfile I A) : ℝ :=
  sharedJoint σ s a / sharedProb H s

def cont (σ : ∀ i, Obs Z H V i → DiscreteProb (A i)) (s : Word Z k) (a : ActionProfile I A) : ℝ :=
  avg fun z => mu σ (extend s z) a

def marg (p : ActionProfile I A → ℝ) (i : I) (a : A i) : ℝ :=
  ∑ b, if b i = a then p b else 0

/-- P12. General decomposition, including both marginal statements. -/
def decompositionStatement (Z : Type) [Fintype Z] [Nonempty Z] (H : ℕ)
    (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (A : I → Type) [∀ i, Fintype (A i)] : Prop :=
  ∀ (σ : ∀ i, Obs Z H V i → DiscreteProb (A i)) {k : ℕ} (s : Word Z k), k ≤ H →
    (∀ i, marg (mu σ s) i = Q σ s i) ∧
    (k < H →
      (∀ a, mu σ s a = 1 / ((H+1-k : ℕ) : ℝ) * jointLaw (Q σ s) a +
        ((H-k : ℕ) : ℝ) / ((H+1-k : ℕ) : ℝ) * cont σ s a) ∧
      (∀ i, marg (cont σ s) i = Q σ s i)) ∧
    (k = H → mu σ s = jointLaw (Q σ s)) ∧
    (∀ i, IsProbability (Q σ s i)) ∧ IsProbability (mu σ s) ∧
    sharedProb H s = ((H+1-k : ℕ) : ℝ) / Fintype.card (Word Z k) / (H+1 : ℕ) ∧
    0 < sharedProb H s

end KM.PartA
