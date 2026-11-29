import KM.V3.PriorTargets

/-! Appendix A.3 and A.4. Earlier sections are imported above.
All statements in this module concern the same explicit four-component prior. -/

noncomputable section

open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data

open Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Prior.Data I A)

/-- Eq. (phi_hat). -/
def phiHat (σ : D.Strategy) (x : D.Large) (i j : I) (hji : j ≠ i) (a : A j) : ℝ :=
  (∑ r : Fin D.J, σ j (D.threshold j x i hji.symm r) a) / D.J

/-- Lemma F (i)–(iv), including indifference at a threshold. -/
def AddedTypesStatement : Prop :=
  ∀ (h : D.Valid) (σ : D.Strategy), (D.elaboration h).IsBNE σ →
    (∀ i a, σ i (D.commit i a) a = 1) ∧
    (∀ (x : D.Large) (i j : I) (hji : j ≠ i) (r : Fin D.J) (l : Cut A j),
      let θ := theta D.b (D.X σ x.val) j l
      (signal r < θ → σ i (D.compare i x j hji r l) (D.designatedOne i) = 1) ∧
      (θ < signal r → σ i (D.compare i x j hji r l) (D.designatedZero i) = 1)) ∧
    (∀ (x : D.Large) (i j : I) (hji : j ≠ i) (r : Fin D.J),
      (∀ l, signal r ≠ theta D.b (D.X σ x.val) j l) →
      ∀ a : A j, (Geometry.enum j a).val = thresholdIndex D.b (D.X σ x.val) j (signal r) →
        σ j (D.threshold j x i hji.symm r) a = 1) ∧
    ∀ (x : D.Large) (i j : I) (hji : j ≠ i),
      tv (D.phiHat σ x i j hji) (phi D.b (D.X σ x.val) j) ≤
        2 * (Fintype.card (A j) - 1 : ℝ) / D.J

def originalY (hr : D.RuleRangeStatement) (σ : D.Strategy) (o : D.Original)
    (i : I) (a : A i) : ℝ :=
  Comparison.conditionalValue D.nu (Geometry.V D.g D.b) (D.rules hr σ)
    (Nat.le_of_lt o.1.isLt) o.2.1 ⟨i, a⟩

def valueAt (σ : D.Strategy) (x : D.Full) (i : I) (a : A i) : ℝ :=
  Geometry.V D.g D.b (WithLp.toLp 2 (D.X σ x)) ⟨i, a⟩

def valueAtLarge (σ : D.Strategy) (x : D.Large) (i : I) (a : A i) : ℝ :=
  score D.g i (fun c => ∏ j : {j : I // j ≠ i}, D.phiHat σ x i j.1 j.2 (c j)) a

def regularError : ℝ := payoffBound D.g * (4 * (Fintype.card (Coord A) : ℝ) + D.b) / D.J

/-- Eq. (Pi1). -/
def SmallContributionStatement : Prop :=
  ∀ (h : D.Valid) (σ : D.Strategy), (D.elaboration h).IsBNE σ →
    ∀ i (o : D.Original) a, D.numerator D.pi1 σ i (D.orig i o) a =
      ∑ x : D.Small, if D.consistent x.val o then
        (D.fullMass / ((D.N : ℝ) * D.J)) * D.valueAt σ x.val i a else 0

/-- Eq. (Pi2). -/
def LargeContributionStatement : Prop :=
  ∀ (h : D.Valid) (σ : D.Strategy), (D.elaboration h).IsBNE σ →
    ∀ i (o : D.Original) a, D.numerator D.pi2 σ i (D.orig i o) a =
      ∑ x : D.Large, if D.consistent x.val o then
        (D.fullMass / ((D.N : ℝ) * D.J)) * D.valueAtLarge σ x i a else 0

/-- Eq. (Pi2_error), including the bound by the number of cumulative coordinates. -/
def LargeErrorStatement : Prop :=
  ∀ (h : D.Valid) (σ : D.Strategy), (D.elaboration h).IsBNE σ →
    ∀ (i : I) (x : D.Large),
      let K := 2 * payoffBound D.g *
        ∑ j : {j : I // j ≠ i}, 2 * (Fintype.card (A j.val) - 1 : ℝ) / D.J
      ‖D.valueAtLarge σ x i - D.valueAt σ x.val i‖ ≤ K ∧
        K ≤ 4 * payoffBound D.g * Fintype.card (Coord A) / D.J

/-- Eq. (Pi12). The error averages products conditional on the *full* noise sequence. -/
def CombinedContributionStatement : Prop :=
  ∀ (hr : D.RuleRangeStatement) (h : D.Valid) (σ : D.Strategy), (D.elaboration h).IsBNE σ →
    ∀ i (o : D.Original),
      let e₂ := fun a : A i => ∑ x : D.Large, if D.consistent x.val o then
        D.fullMass / ((D.N : ℝ) * D.J * D.refMarginal o) *
          (D.valueAtLarge σ x i a - D.valueAt σ x.val i a) else 0
      ‖e₂‖ ≤ 4 * payoffBound D.g * Fintype.card (Coord A) / D.J ∧
        ∀ a, D.numerator D.pi1 σ i (D.orig i o) a + D.numerator D.pi2 σ i (D.orig i o) a =
          D.refMarginal o * (D.originalY hr σ o i a + e₂ a)

def ComparisonContributionStatement : Prop :=
  ∀ (h : D.Valid) (σ : D.Strategy), (D.elaboration h).IsBNE σ →
    ∀ i (o : D.Original), ‖D.numerator D.pi3 σ i (D.orig i o)‖ ≤
      payoffBound D.g * (D.b / D.J) * D.refMarginal o

def SignalContributionStatement : Prop :=
  ∀ (h : D.Valid) (σ : D.Strategy), (D.elaboration h).IsBNE σ →
    ∀ i (o : D.Original) a, D.numerator D.pi4 σ i (D.orig i o) a =
      D.b * signal o.2.2 * D.refMarginal o * D.v i a

/-- Lemma G, eq. (goal). -/
def OriginalPayoffsStatement : Prop :=
  ∀ (hr : D.RuleRangeStatement) (h : D.Valid) (σ : D.Strategy), (D.elaboration h).IsBNE σ →
    ∀ i (o : D.Original), ∃ e : A i → ℝ, ‖e‖ ≤ D.regularError ∧
      ∀ a, D.numerator D.pi σ i (D.orig i o) a =
        D.refMarginal o * (D.originalY hr σ o i a + D.b * signal o.2.2 * D.v i a + e a)

/-- Eq. (eJ). -/
def responseError : ℝ :=
  Real.sqrt (Fintype.card (Coord A)) * sSup (Set.range fun i =>
    respLip D.b i (D.v i) * (D.regularError + D.b * ‖D.v i‖ / (2 * D.J)))

/-- Lemma H. Injectivity is the property of the fixed beliefs chosen in A.2. -/
def BNEResponseStatement : Prop :=
  (∀ i, Function.Injective (D.v i)) →
    ∀ (hr : D.RuleRangeStatement) (h : D.Valid) (σ : D.Strategy),
    (D.elaboration h).IsBNE σ → 0 ≤ D.responseError ∧
      ∀ k ξ, ‖(D.rules hr σ k ξ : Comparison.Vec (Coord A)) -
        f D.b D.v (Comparison.conditionalValue D.nu (Geometry.V D.g D.b)
          (D.rules hr σ) (Nat.le_of_lt k.isLt) ξ)‖ ≤ D.responseError

def originalEvent : Set D.Profile := {t | ∀ i, D.isOriginal i (t i)}

/-- Lemma I. -/
def NormalStatement : Prop :=
  ∀ h : D.Valid,
    (∀ i (o : D.Original), (D.elaboration h).IsNormal D.g i (D.orig i o)) ∧
    1 - (D.elaboration h).prior.eventMass D.originalEvent ≤ (2 * (Fintype.card I : ℝ) + 2) * D.b ∧
    (2 * (Fintype.card I : ℝ) + 2) * D.b < (3 * (Fintype.card I : ℝ) + 4) * D.b

def cumulativeVector (σ : D.Strategy) (x : D.Full) : Comparison.Vec (Coord A) :=
  WithLp.toLp 2 (D.Z σ x)

def productAverage (σ : D.Strategy) (x : D.Full) (a : ActionProfile I A) : ℝ :=
  ∏ j, D.averageAction σ x j (a j)

/-- Eq. (Z_close), uniform in BNE and full paths, with N fixed before J. -/
def ZCloseStatement : Prop :=
  (∀ i, Function.Injective (D.v i)) →
  SuitableN (A := A) (fLip D.b D.v) (vBound D.g D.b) D.nu D.N →
  ∀ τ : ℝ, 0 < τ → ∃ J₀ : ℕ, ∀ (J : ℕ) (hJ : 0 < J), J₀ ≤ J →
    let E := { D with J := J, J_pos := hJ }
    ∀ (h : E.Valid) (σ σ' : E.Strategy), (E.elaboration h).IsBNE σ → (E.elaboration h).IsBNE σ' →
      ∀ x : E.Full, ‖E.cumulativeVector σ x - E.cumulativeVector σ' x‖ < τ

/-- Eq. (outcome_split), which also holds off equilibrium. -/
def OutcomeSplitStatement : Prop :=
  ∀ (h : D.Valid) (σ : D.Strategy) (a : ActionProfile I A),
    (D.elaboration h).outcomeMass σ a =
      (1 - D.b) ^ (Fintype.card I - 1) / D.totalMass *
        (∑ x : D.Small, D.fullMass * D.productAverage σ x.val a) +
      ∑ t : D.Profile, if t ∈ D.originalEvent then 0
        else D.priorMass t * ∏ i, σ i (t i) (a i)

/-- Eq. (diameter_1). B is finite and nonempty by Lemma D. -/
def DiameterOneStatement : Prop :=
  ∀ (h : D.Valid) (σ σ' : D.Strategy),
    tv ((D.elaboration h).outcomeMass σ) ((D.elaboration h).outcomeMass σ') ≤
      sSup (Set.range fun x : D.Small => tv (D.productAverage σ x.val) (D.productAverage σ' x.val)) +
        (1 - (D.elaboration h).prior.eventMass D.originalEvent)

/-- Eq. (diameter_2), pointwise after applying the comparison at tolerance τ. -/
def DiameterTwoStatement : Prop :=
  ∀ (σ σ' : D.Strategy) (x : D.Full) (ρ : ℝ), 0 < ρ →
    let d := Real.sqrt (Fintype.card (Coord A))
    let τ := ρ / (2 * d)
    let v := D.cumulativeVector σ x - D.cumulativeVector σ' x
    ‖v‖ < τ →
      tv (D.productAverage σ x) (D.productAverage σ' x) ≤ ∑ c, |v c| ∧
      (∑ c, |v c|) ≤ d * ‖v‖ ∧ d * ‖v‖ < d * τ ∧ d * τ = ρ / 2

end KM.V3.Prior.Data
