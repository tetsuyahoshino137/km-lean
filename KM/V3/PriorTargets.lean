import KM.V3.GeometryTargets
import KM.V3.ComparisonTargets
import KM.Corollary

/-! Appendix A.2. Finite types, payoff tables, the four components of
the common prior, and the averages that enter the comparison theorem. -/

noncomputable section

open scoped BigOperators
open Classical

namespace KM.V3.Prior

open Geometry

structure Data (I : Type) (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] where
  g : BaseGame I A
  q0 : ∀ i, DiscreteProb (Opp A i)
  b : ℝ
  N : ℕ
  J : ℕ
  hI : 2 ≤ Fintype.card I
  hA : ∀ i, 2 ≤ Fintype.card (A i)
  b_pos : 0 < b
  b_lt_half : b < 1 / 2
  N_pos : 0 < N
  J_pos : 0 < J

namespace Data

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

abbrev nu : ℝ := Geometry.nu (A := A) D.b
abbrev Full := Comparison.History (Coord A) D.J D.N
abbrev Original := Σ k : Fin D.N, Comparison.History (Coord A) D.J k.val × Fin D.J
abbrev Large := {x : D.Full // ¬ small (A := A) D.b D.nu x}
abbrev Small := {x : D.Full // small (A := A) D.b D.nu x}

abbrev Thr (i : I) := D.Large × {j : I // j ≠ i} × Fin D.J
abbrev Cmp (i : I) := Σ j : {j : I // j ≠ i}, D.Large × Fin D.J × Cut A j.val
abbrev Ty (i : I) := D.Original ⊕ A i ⊕ D.Thr i ⊕ D.Cmp i
abbrev Profile := ∀ i, D.Ty i
abbrev Strategy := ∀ i, D.Ty i → DiscreteProb (A i)

def orig (i : I) (o : D.Original) : D.Ty i := Sum.inl o
def commit (i : I) (a : A i) : D.Ty i := Sum.inr (Sum.inl a)
def threshold (i : I) (x : D.Large) (j : I) (hj : j ≠ i) (r : Fin D.J) : D.Ty i :=
  Sum.inr (Sum.inr (Sum.inl (x, ⟨j, hj⟩, r)))
def compare (i : I) (x : D.Large) (j : I) (hj : j ≠ i) (r : Fin D.J) (l : Cut A j) :
    D.Ty i := Sum.inr (Sum.inr (Sum.inr ⟨⟨j, hj⟩, x, r, l⟩))

def originalAt (x : D.Full) (k : Fin D.N) (s : Fin D.J) : D.Original :=
  ⟨k, Comparison.prefix (Nat.le_of_lt k.isLt) x, s⟩

def consistent (x : D.Full) (o : D.Original) : Prop :=
  Comparison.prefix (Nat.le_of_lt o.1.isLt) x = o.2.1

def isOriginal (i : I) (t : D.Ty i) : Prop := ∃ o, t = D.orig i o

def v (i : I) : A i → ℝ := Geometry.score D.g i (D.q0 i).mass

def fullMass : ℝ := 1 / (D.J : ℝ) ^ (Fintype.card (Coord A) * D.N)

def refMarginal (o : D.Original) : ℝ :=
  1 / ((D.N : ℝ) * D.J * (D.J : ℝ) ^ (Fintype.card (Coord A) * o.1.val))

def designatedZero (i : I) : A i :=
  (Geometry.enum (A := A) i).symm ⟨0, by have := D.hA i; omega⟩
def designatedOne (i : I) : A i :=
  (Geometry.enum (A := A) i).symm ⟨1, by have := D.hA i; omega⟩

def chi (x : D.Full) (j : I) (r : Fin D.J) (l : Cut A j) : ℝ :=
  theta D.b (fun c => D.nu * W (A := A) x c) j l - signal r

def comparisonPayoff (i : I) (c : D.Cmp i) (a : ActionProfile I A) (t : D.Profile) : ℝ :=
  let j := c.1.val
  let x := c.2.1
  let r := c.2.2.1
  let l := c.2.2.2
  let χ := D.chi x.val j r l
  if ∃ o, t j = D.orig j o then
    if a i = D.designatedOne i then
      ((1 - D.b) * (if first j l (a j) then 1 else 0) + χ) / (2 - D.b + |χ|)
    else if a i = D.designatedZero i then 0 else -1
  else 0

def thresholdPayoff (j : I) (u : D.Thr j) (a : ActionProfile I A) (t : D.Profile) : ℝ :=
  let x := u.1
  let i := u.2.1
  let r := u.2.2
  let m := Fintype.card (A j)
  if h : ∃ l : Cut A j, t i.val = D.compare i.val x j (Ne.symm i.property) r l then
    let l := Classical.choose h
    if (Geometry.enum (A := A) j (a j)).val = l.val then
      ((m : ℝ) - ((l.val : ℝ) + 1)) / m * (if a i.val = D.designatedOne i.val then 1 else 0)
    else if (Geometry.enum (A := A) j (a j)).val + 1 = m then
      1 / (2 * (m : ℝ) * (m - 1 : ℝ))
    else 0
  else 0

def payoff (i : I) (a : ActionProfile I A) (t : D.Profile) : ℝ :=
  match t i with
  | .inl _ => D.g i a
  | .inr (.inl b) => if a i = b then 1 else 0
  | .inr (.inr (.inl u)) => D.thresholdPayoff i u a t
  | .inr (.inr (.inr c)) => D.comparisonPayoff i c a t

def lambda (x : D.Small) (j : I) (tj : D.Ty j) : ℝ :=
  match tj with
  | .inl o => if D.consistent x.val o then (1 - D.b) / ((D.N : ℝ) * D.J) else 0
  | .inr (.inl a) => D.b * biasMass D.b D.nu x.val j a
  | _ => 0

def pi1 (t : D.Profile) : ℝ :=
  ∑ x : D.Small, (D.fullMass / (1 - D.b)) * ∏ j, D.lambda x j (t j)

def largeSupport (t : D.Profile) : Prop :=
  ∃ (x : D.Large) (i : I) (o : D.Original), D.consistent x.val o ∧ t i = D.orig i o ∧
    ∀ j : {j : I // j ≠ i}, ∃ r, t j.val = D.threshold j.val x i (Ne.symm j.property) r

def pi2 (t : D.Profile) : ℝ :=
  if D.largeSupport t then D.fullMass / ((D.N : ℝ) * (D.J : ℝ) ^ Fintype.card I) else 0

def comparisonSupport (t : D.Profile) : Prop :=
  ∃ (i j : I) (hji : j ≠ i) (x : D.Large) (r : Fin D.J) (l : Cut A j),
    t i = D.compare i x j hji r l ∧
    ((∃ o : D.Original, D.consistent x.val o ∧ t j = D.orig j o) ∨
      t j = D.threshold j x i (Ne.symm hji) r) ∧
    ∀ k : I, k ≠ i → k ≠ j → t k = D.commit k (D.designatedZero k)

def delta : ℝ :=
  if Nonempty D.Large then (D.b / D.J) * sInf (Set.range D.refMarginal) else 0

def kappa : ℝ :=
  D.delta / Fintype.card {t : D.Profile // D.comparisonSupport t}

def pi3 (t : D.Profile) : ℝ := if D.comparisonSupport t then D.kappa else 0

def signalSupport (t : D.Profile) (i : I) (o : D.Original) (c : Opp A i) : Prop :=
  t i = D.orig i o ∧ ∀ j : {j : I // j ≠ i}, t j.val = D.commit j.val (c j)

def pi4 (t : D.Profile) : ℝ :=
  ∑ i, ∑ o : D.Original, ∑ c : Opp A i,
    if D.signalSupport t i o c then D.b * signal o.2.2 * D.refMarginal o * D.q0 i c else 0

def pi (t : D.Profile) : ℝ := D.pi1 t + D.pi2 t + D.pi3 t + D.pi4 t
def totalMass : ℝ := ∑ t : D.Profile, D.pi t
def priorMass (t : D.Profile) : ℝ := D.pi t / D.totalMass

def ProbSmall : ℝ := ∑ _x : D.Small, D.fullMass
def ProbLarge : ℝ := ∑ _x : D.Large, D.fullMass

def Valid : Prop :=
  IsProbability D.priorMass ∧
  (∀ i (u : D.Ty i), 0 < ∑ t : D.Profile, if t i = u then D.priorMass t else 0) ∧
  ∃ M : ℝ, 0 ≤ M ∧ ∀ i a t, |D.payoff i a t| ≤ M

def elaboration (h : D.Valid) : Elaboration I A := by
  let law : DiscreteProb D.Profile := ⟨D.priorMass, h.1.1, (hasSum_fintype _).summable,
    by rw [tsum_fintype]; exact h.1.2⟩
  refine ⟨D.Ty, fun _ => inferInstance, law, ?_, D.payoff, h.2.2⟩
  intro i u
  simpa only [typeMarginal, DiscreteProb.eventMass, Set.mem_setOf_eq, tsum_fintype, law] using
    h.2.1 i u

/-- Formula (pi_signal), including its zero clause, directly on profiles. -/
def SignalFormulaStatement : Prop :=
  (∀ t i o c, D.signalSupport t i o c →
    D.pi4 t = D.b * signal o.2.2 * D.refMarginal o * D.q0 i c) ∧
  ∀ t, (¬ ∃ i o c, D.signalSupport t i o c) → D.pi4 t = 0

def TotalMassStatement : Prop :=
  (∑ t, D.pi1 t) = D.ProbSmall / (1 - D.b) ∧
  (∑ t, D.pi2 t) = (Fintype.card I : ℝ) * D.ProbLarge ∧
  (∑ t, D.pi3 t) = D.delta ∧
  (∑ t, D.pi4 t) = (Fintype.card I : ℝ) * D.b / 2

def ConstructionStatement : Prop := D.Valid ∧ ∀ h : D.Valid, (D.elaboration h).IsFinite

def numerator (mass : D.Profile → ℝ) (σ : D.Strategy) (i : I) (ti : D.Ty i) (ai : A i) : ℝ :=
  ∑ t : D.Profile, if t i = ti then
    mass t * ∑ a : Opp A i, D.payoff i (Geometry.insert i ai a) t *
      ∏ j : {j : I // j ≠ i}, σ j.val (t j.val) (a j)
    else 0

def unnormalizedMarginal (i : I) (u : D.Ty i) : ℝ :=
  ∑ t : D.Profile, if t i = u then D.pi t else 0

def NumeratorBridgeStatement : Prop :=
  ∀ (h : D.Valid) (σ : D.Strategy) i ti ai,
    (D.elaboration h).interimPayoff σ i ti ai =
      D.numerator D.pi σ i ti ai / D.unnormalizedMarginal i ti

def rule (σ : D.Strategy) (k : Fin D.N) (ξ : Comparison.History (Coord A) D.J k.val)
    (c : Coord A) : ℝ :=
  (∑ s : Fin D.J, cum c.1 (σ c.1 (D.orig c.1 ⟨k, ξ, s⟩)).mass c.2) / D.J

def averageAction (σ : D.Strategy) (ξ : D.Full) (j : I) (a : A j) : ℝ :=
  (∑ k : Fin D.N, ∑ s : Fin D.J, σ j (D.orig j (D.originalAt ξ k s)) a) / ((D.N : ℝ) * D.J)

def Z (σ : D.Strategy) (ξ : D.Full) (c : Coord A) : ℝ :=
  (∑ k : Fin D.N, D.rule σ k (Comparison.prefix (Nat.le_of_lt k.isLt) ξ) c) / D.N

def X (σ : D.Strategy) (ξ : D.Full) (c : Coord A) : ℝ :=
  D.Z σ ξ c + D.nu * W (A := A) ξ c

def RuleRangeStatement : Prop :=
  ∀ σ k ξ, WithLp.toLp 2 (D.rule σ k ξ) ∈ Geometry.P (A := A)

def rules (h : D.RuleRangeStatement) (σ : D.Strategy) :
    Comparison.Rules (Geometry.P (A := A)) D.N D.J :=
  fun k ξ => ⟨WithLp.toLp 2 (D.rule σ k ξ), h σ k ξ⟩

def RuleIdentitiesStatement : Prop :=
  ∀ h : D.RuleRangeStatement, ∀ σ ξ,
    (∀ c, Comparison.averageRule (D.rules h σ) ξ c = D.Z σ ξ c) ∧
    (∀ c, Comparison.partialSum D.nu (D.rules h σ) (Nat.le_refl D.N) ξ c = D.X σ ξ c) ∧
    ∀ c : Coord A, D.Z σ ξ c = cum c.1 (D.averageAction σ ξ c.1) c.2

def MixtureStatement : Prop :=
  ∀ (x : D.Small) (j : I) (σ : D.Strategy) (a : A j),
    phi D.b (D.X σ x.val) j a =
      (1 - D.b) * D.averageAction σ x.val j a + D.b * biasMass D.b D.nu x.val j a

def ChiIdentityStatement : Prop :=
  ∀ (x : D.Large) (j : I) (σ : D.Strategy) (r : Fin D.J) (l : Cut A j),
    theta D.b (D.X σ x.val) j l - signal r =
      (1 - D.b) * D.Z σ x.val ⟨j, l⟩ + D.chi x.val j r l

end Data
end KM.V3.Prior
