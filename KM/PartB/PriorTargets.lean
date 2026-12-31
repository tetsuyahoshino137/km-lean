import KM.PartB.GridTargets

/-!
## Common prior and payoff table of Appendix A

We first put both measures on all type profiles. Only after normalization
do we restrict the right summand of each type space to actions whose
commitment types have positive marginal. No observation includes a
component label or the shared length.
-/

noncomputable section
open Classical
namespace KM.PartB
open KM.PartA

variable {I : Type} {A : I → Type} {H J : ℕ} {b : ℝ}

abbrev RawTy (A : I → Type) (H J : ℕ) (i : I) := SeqB A H J ⊕ A i
abbrev RawState (A : I → Type) (H J : ℕ) := ∀ i, RawTy A H J i

def rawSeq (s : ∀ i, SeqTy A H J i) : RawState A H J :=
  fun i => .inl (s i)

/-- Only the opponents' coordinates of c enter the profile. -/
def comProfile (i : I) (w : SeqB A H J) (c : ActionProfile I A) : RawState A H J :=
  fun j => if j = i then .inl w else .inr (c j)

def ComProfileStatement (A : I → Type) (H J : ℕ) : Prop :=
  ∀ (i : I) (w : SeqB A H J) (c d : ActionProfile I A),
    comProfile i w c = comProfile i w d ↔ ∀ j, j ≠ i → c j = d j

variable [Fintype I] [∀ i, Fintype (A i)]

def unitMass (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) : ℝ :=
  1 / (Fintype.card (SeqB A H J) : ℝ)

/-- The summand in eq:b_mass, extended by zero on atypical sequences. -/
def comAtom (b : ℝ) (w : SeqB A H J) (c : ActionProfile I A) : ℝ :=
  if typical b w then unitMass A H J * mean b w c else 0

def rawMain (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (t : RawState A H J) : ℝ :=
  ∑ s : ∀ i, SeqTy A H J i, if rawSeq s = t then
    rawPrior (SigB A J) H (fun _ : I => SigB A J) s else 0

/-- The sum ranges over full action profiles, including c_i. -/
def rawCom (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) (t : RawState A H J) : ℝ :=
  ∑ i : I, ∑ w : SeqB A H J, ∑ c : ActionProfile I A,
    if comProfile i w c = t then comAtom b w c else 0

def MainNonnegStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) : Prop :=
  0 < J → ∀ t, 0 ≤ rawMain A H J t

def AtomNonnegStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  ∀ (w : SeqB A H J) c, 0 ≤ comAtom b w c

def ComNonnegStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  ∀ t, 0 ≤ rawCom A H J b t

def MainSupportStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) : Prop :=
  ∀ t, 0 < rawMain A H J t → ∀ i, ∃ w, t i = .inl w

def UniqueSequenceStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  ∀ t, 0 < rawCom A H J b t → ∃! i, ∃ w, t i = .inl w

def CommitmentSupportStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → ∀ t, 0 < rawCom A H J b t → ∃ j, ∃ a, t j = .inr a

def DisjointStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → ∀ t, 0 < rawMain A H J t → rawCom A H J b t = 0

def RawMainAtStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) : Prop :=
  0 < J → ∀ (i : I) (w : SeqB A H J),
    (∑ t : RawState A H J, if t i = .inl w then rawMain A H J t else 0) = unitMass A H J

def RawComAtStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  ∀ (i : I) (w : SeqB A H J),
    (∑ t : RawState A H J, if t i = .inl w then rawCom A H J b t else 0) =
      unitMass A H J * omega b w

def MainTotalStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) : Prop :=
  0 < J → ∑ t, rawMain A H J t = 1

def ComTotalStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  ∑ t, rawCom A H J b t = bigOmega A H J b

def priorBefore (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) (t : RawState A H J) : ℝ :=
  (rawMain A H J t + rawCom A H J b t) / (1 + bigOmega A H J b)

def rawMarg (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) (i : I) (ti : RawTy A H J i) : ℝ :=
  ∑ t : RawState A H J, if t i = ti then priorBefore A H J b t else 0

def PriorBeforeNonnegStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ∀ t, 0 ≤ priorBefore A H J b t

def PriorBeforeTotalStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ∑ t, priorBefore A H J b t = 1

def SequencePositiveStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ∀ (i : I) (w : SeqB A H J), 0 < rawMarg A H J b i (.inl w)

/-- Pruning affects only the commitment summand. -/
abbrev TyB (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) (i : I) :=
  SeqB A H J ⊕ {a : A i // 0 < rawMarg A H J b i (.inr a)}

abbrev StateB (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) := ∀ i, TyB A H J b i

def rawOf {i : I} (ti : TyB A H J b i) : RawTy A H J i :=
  Sum.map id Subtype.val ti

def castRaw (t : StateB A H J b) : RawState A H J := fun i => rawOf (t i)

def seqProfile (s : ∀ i, SeqTy A H J i) (b : ℝ) : StateB A H J b :=
  fun i => .inl (s i)

def isMain (t : StateB A H J b) : Prop := ∀ i, ∃ w, t i = .inl w

def mainMass (t : StateB A H J b) : ℝ := rawMain A H J (castRaw t)
def comMass (t : StateB A H J b) : ℝ := rawCom A H J b (castRaw t)
def priorB (t : StateB A H J b) : ℝ := priorBefore A H J b (castRaw t)

/-- The restriction preserves integration against the normalized prior. -/
def RestrictionStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ∀ f : RawState A H J → ℝ,
    (∑ t : StateB A H J b, priorB t * f (castRaw t)) =
      ∑ t, priorBefore A H J b t * f t

def MainAtStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ∀ (i : I) (w : SeqB A H J),
    (∑ t : StateB A H J b, if t i = .inl w then mainMass t else 0) = unitMass A H J

def ComAtStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ∀ (i : I) (w : SeqB A H J),
    (∑ t : StateB A H J b, if t i = .inl w then comMass t else 0) =
      unitMass A H J * omega b w

def PriorNonnegStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ∀ t : StateB A H J b, 0 ≤ priorB t

def PriorTotalStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ∑ t : StateB A H J b, priorB t = 1

def RetainedMarginalStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ∀ (i : I) (ti : TyB A H J b i),
    (∑ t : StateB A H J b, if t i = ti then priorB t else 0) = rawMarg A H J b i (rawOf ti)

def RetainedPositiveStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ∀ (i : I) (ti : TyB A H J b i),
    0 < ∑ t : StateB A H J b, if t i = ti then priorB t else 0

/-- eq:b_payoff, depending on the player's own type. -/
def payoffB (g : BaseGame I A) (i : I) (a : ActionProfile I A) (t : StateB A H J b) : ℝ :=
  match t i with
  | .inl w => if typical b w then g i a else g i a + G g i (a i) (mean b w)
  | .inr c => if a i = c.val then 1 else 0

def PayoffBoundedStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ i a (t : StateB A H J b), |payoffB g i a t| ≤ M

structure ValidData (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop where
  nonneg : ∀ t : StateB A H J b, 0 ≤ priorB t
  summable : Summable (fun t : StateB A H J b => priorB t)
  total : ∑' t : StateB A H J b, priorB t = 1
  positive : ∀ i ti, 0 < typeMarginal I (T := TyB A H J b)
    ⟨priorB, nonneg, summable, total⟩ i ti
  bounded : PayoffBoundedStatement g H J b

def gameB {g : BaseGame I A} (v : ValidData g H J b) : Elaboration I A where
  Types := TyB A H J b
  countable_types := fun _ => inferInstance
  prior := ⟨priorB, v.nonneg, v.summable, v.total⟩
  positive_marginal := v.positive
  payoff := payoffB g
  payoff_bounded := v.bounded

def ConstructionStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  0 < J → ValidData g H J b

def play {g : BaseGame I A} (v : ValidData g H J b) (σ : (gameB v).Strategy) : Policy A H J :=
  fun i w => σ i (.inl w)

end KM.PartB
