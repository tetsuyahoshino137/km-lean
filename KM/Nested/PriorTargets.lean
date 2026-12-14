import KM.Nested.Core

/-!
# One prior, removal of unused types, and equilibrium incentives

The raw label space contains a separate commitment label for every action.
All weights on the same state are added before restricting the prior to
positive marginal labels. The transfer identity uses arbitrary tests on
raw states, so its instances cover both outcomes and interim incentives.
-/

noncomputable section
namespace KM.Nested
open Classical

variable {I : Type} (A : I → Type)

abbrev Raw (N J : ℕ) (i : I) := Word A N J ⊕ A i
abbrev RawState (N J : ℕ) := ∀ i, Raw A N J i

variable {A} {N J : ℕ}

def allLists (x : I → Word A N J) : RawState A N J := fun i => .inl (x i)
def meeting (i : I) (w : Word A N J) (c : ∀ j, A j) : RawState A N J :=
  fun j => if j = i then .inl w else .inr (c j)

variable [Fintype I] [∀ i, Fintype (A i)]

def added (b : ℝ) (_i : I) (w : Word A N J) (c : ∀ j, A j) : ℝ :=
  if Regular b w then z A N J * v b w c else 0

def Lambda (b : ℝ) (w : Word A N J) : ℝ := ∑ c, v b w c

def R (A : I → Type) [∀ i, Fintype (A i)] (b : ℝ) (N J : ℕ) : ℝ :=
  ∑ i : I, ∑ w : Word A N J, ∑ c, added b i w c

def extra (b : ℝ) (f : RawState A N J → ℝ) : ℝ :=
  ∑ i : I, ∑ w : Word A N J, ∑ c, added b i w c * f (meeting i w c)

def rawMass (b : ℝ) (t : RawState A N J) : ℝ :=
  draw (fun x => if allLists x = t then 1 else 0) +
  extra b (fun y => if y = t then 1 else 0)

def rawMarg (b : ℝ) (i : I) (l : Raw A N J i) : ℝ :=
  ∑ t : RawState A N J, rawMass b t * (if t i = l then 1 else 0)

abbrev Active (A : I → Type) [∀ i, Fintype (A i)] (b : ℝ) (N J : ℕ) (i : I) :=
  {l : Raw A N J i // 0 < rawMarg b i l}

abbrev ActiveState (A : I → Type) [∀ i, Fintype (A i)] (b : ℝ) (N J : ℕ) :=
  ∀ i, Active A b N J i

variable {b : ℝ} {g : BaseGame I A}

def unpack (t : ActiveState A b N J) : RawState A N J := fun i => (t i).val

def tablePay (g : BaseGame I A) (b : ℝ) (i : I) (a : ∀ j, A j) (l : Raw A N J i) : ℝ :=
  match l with
  | .inl w => if Regular b w then g i a else g i a + V g i (a i) (v b w)
  | .inr c => if a i = c then 1 else 0

structure Experiment (g : BaseGame I A) (b : ℝ) (N J : ℕ) where
  prior : DiscreteProb (ActiveState A b N J)
  canon : ∀ t, prior t = rawMass b (unpack t) / (1 + R A b N J)
  pos : ∀ i l, 0 < typeMarginal I prior i l
  alive : ∀ i (w : Word A N J), 0 < rawMarg b i (Sum.inl w)
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ i a (t : ActiveState A b N J), |tablePay g b i a (unpack t i)| ≤ M

def Experiment.game (E : Experiment g b N J) : Elaboration I A where
  Types := Active A b N J
  countable_types := fun _ => inferInstance
  prior := E.prior
  positive_marginal := E.pos
  payoff := fun i a t => tablePay g b i a (unpack t i)
  payoff_bounded := E.bound

def Experiment.list (E : Experiment g b N J) (i : I) (w : Word A N J) : Active A b N J i :=
  ⟨.inl w, E.alive i w⟩

def Experiment.lists (E : Experiment g b N J) (σ : E.game.Strategy) : Policy A N J :=
  fun i w => σ i (E.list i w)

/-- Off support, a discarded commitment label can be treated as pure. -/
def Experiment.extend (E : Experiment g b N J) (σ : E.game.Strategy)
    (i : I) (l : Raw A N J i) : DiscreteProb (A i) :=
  match l with
  | .inl w => E.lists σ i w
  | .inr d =>
    if h : 0 < rawMarg (N := N) (J := J) (A := A) b i (.inr d) then σ i ⟨.inr d, h⟩
    else ⟨fun a => if a = d then 1 else 0, fun _ => by dsimp only; split <;> norm_num,
      (hasSum_fintype _).summable, by rw [tsum_fintype]; simp⟩

variable (A) (b) (N J)

def RawMassStatement : Prop :=
  ∀ f : RawState A N J → ℝ, (∑ t, rawMass b t * f t) =
    draw (fun x => f (allLists x)) + extra b f

def RemovalStatement : Prop :=
  ∀ f : RawState A N J → ℝ, (∑ t : ActiveState A b N J, rawMass b (unpack t) * f (unpack t)) =
    ∑ t, rawMass b t * f t

def MassStatement [NeZero N] [NeZero J] : Prop :=
  (∑ t : RawState A N J, rawMass b t) = 1 + R A b N J

def ListMarginalStatement [NeZero N] [NeZero J] : Prop :=
  ∀ i : I, ∀ w : Word A N J, rawMarg b i (Sum.inl w) =
    z A N J * (1 + if Regular b w then Lambda b w else 0)

def FiniteExperimentStatement [NeZero N] [NeZero J] (g : BaseGame I A) : Prop :=
  ∃ E : Experiment g b N J, E.game.IsFinite

variable {A b N J} (E : Experiment g b N J)

def TransferStatement : Prop :=
  ∀ f : RawState A N J → ℝ, (∑ t : ActiveState A b N J, E.prior t * f (unpack t)) =
    (draw (fun x => f (allLists x)) + extra b f) / (1 + R A b N J)

def NormalStatement : Prop :=
  ∀ i (w : Word A N J), Regular b w → E.game.IsNormal g i (E.list i w)

def CommitStatement : Prop :=
  ∀ σ : E.game.Strategy, E.game.IsBNE σ →
    ∀ i (l : Active A b N J i) (c : A i), l.val = .inr c → σ i l c = 1

/-- Unnormalized payoff test on the fiber of a list. -/
def listTest (σ : E.game.Strategy) (i : I) (w : Word A N J) (a : A i)
    (t : RawState A N J) : ℝ :=
  if t i = .inl w then
    ∑ p : E.game.OpponentAction i,
      (∏ j, E.extend σ j.val (t j.val) (p j)) *
        tablePay g b i (E.game.insertAction i a p) (.inl w)
  else 0

def ListPayStatement [NeZero N] [NeZero J] : Prop :=
  ∀ σ : E.game.Strategy, ∀ i w a,
    draw (fun x => listTest E σ i w a (allLists x)) =
      z A N J * (avg (fun k : Fin N => V g i a (P (E.lists σ) k.val w)) +
        if Regular b w then 0 else V g i a (v b w))

def ExtraPayStatement : Prop :=
  ∀ σ : E.game.Strategy, E.game.IsBNE σ → ∀ i w a,
    extra b (listTest E σ i w a) =
      z A N J * (if Regular b w then V g i a (v b w) else 0)

def InterimStatement [NeZero N] [NeZero J] : Prop :=
  ∀ σ : E.game.Strategy, E.game.IsBNE σ → ∀ i w a,
    E.game.interimPayoff σ i (E.list i w) a =
      V g i a (fun c => X b (E.lists σ) N w c / N) /
        (1 + if Regular b w then Lambda b w else 0)

def IncentivesStatement [NeZero N] [NeZero J] : Prop :=
  ∀ σ : E.game.Strategy, E.game.IsBNE σ → Optimal g b (E.lists σ)

end KM.Nested
