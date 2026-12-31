import KM.PartB.PriorTargets

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
variable {H J : ℕ} {b : ℝ} {g : BaseGame I A}

/-- B6, eq:b_G. No sign restrictions on the weights. -/
def GLinearStatement (g : BaseGame I A) : Prop :=
  ∀ (i : I) (a : A i), IsLinearMap ℝ (G g i a)

/-- B6, eq:b_G on independent mixed actions. -/
def GProductStatement (g : BaseGame I A) : Prop :=
  ∀ (q : ∀ i, A i → ℝ), (∀ i, IsProbability (q i)) →
    ∀ (i : I) (a : A i), G g i a (jointLaw q) =
      ∑ y : ∀ j : {j : I // j ≠ i}, A j,
        (∏ j : {j : I // j ≠ i}, q j (y j)) * g i ((Equiv.piSplitAt i A).symm (a, y))

/-- B9. Marginal in the experiment (before adding commitments). -/
def obsMass (i : I) (w : SeqB A H J) : ℝ :=
  ∑ t, if t i = w then rawPrior (SigB A J) H (fun _ : I => SigB A J) t else 0

def LengthPosteriorStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) : Prop :=
  0 < J → ∀ (i : I) (w : SeqB A H J) (l : Fin (H+1)),
    ((∑ t, if t i = w then rawGiven (SigB A J) H (fun _ : I => SigB A J) l t else 0) /
      ((H : ℝ) + 1)) / obsMass i w = 1 / ((H : ℝ) + 1)

def oppPlayB (σ : Policy A H J) (i : I) (y : ∀ j : {j : I // j ≠ i}, A j)
    (t : ∀ j, SeqTy A H J j) : ℝ :=
  ∏ j : {j : I // j ≠ i}, σ j (t j) (y j)

def experimentBelief (σ : Policy A H J) (i : I) (w : SeqB A H J)
    (y : ∀ j : {j : I // j ≠ i}, A j) : ℝ :=
  (∑ t, if t i = w then rawPrior (SigB A J) H (fun _ : I => SigB A J) t *
    oppPlayB σ i y t else 0) / obsMass i w

def OpponentBeliefStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) : Prop :=
  0 < J → ∀ (σ : Policy A H J) (i : I) (w : SeqB A H J) y,
    experimentBelief σ i w y = avg fun l : Fin (H+1) =>
      ∏ j : {j : I // j ≠ i}, Q σ (pref w.1 (Nat.le_of_lt_succ l.isLt)) j (y j)

/-- Restrict P to the indicated component. -/
def inMain (t : StateB A H J b) : ℝ := if isMain t then priorB t else 0
def inCom (t : StateB A H J b) : ℝ := if ¬isMain t then priorB t else 0

def weightAt (p : StateB A H J b → ℝ) (i : I) (w : SeqB A H J) : ℝ :=
  ∑ t, if t i = .inl w then p t else 0

def givenSeq (p : StateB A H J b → ℝ) (i : I) (w : SeqB A H J)
    (f : StateB A H J b → ℝ) : ℝ :=
  (∑ t, if t i = .inl w then p t * f t else 0) / weightAt p i w

/-- B9, eq:b_main_prob. -/
def MainProbStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → 0 < J → ∀ (v : ValidData g H J b) (i : I) (w : SeqB A H J),
    weightAt (b := b) inMain i w / (gameB v).marginal i (.inl w) = 1 / (1 + omega b w)

/-- B9. Equality of the conditional laws, tested on arbitrary functions of the profile. -/
def MainLawStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → 0 < J → ∀ (i : I) (w : SeqB A H J) (f : StateB A H J b → ℝ),
    givenSeq inMain i w f =
      (∑ t, if t i = w then rawPrior (SigB A J) H (fun _ : I => SigB A J) t *
        f (seqProfile t b) else 0) / obsMass i w

/-- B9. Conditional on commitments, whenever that event has positive mass. -/
def CommitmentLawStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → ∀ (i : I) (w : SeqB A H J), 0 < weightAt (b := b) inCom i w →
    givenSeq (b := b) inCom i w
      (fun t => if ∀ j, j ≠ i → ∃ a, t j = .inr a then 1 else 0) = 1

/-- B10, eq:b_main_payoff, evaluated in the base game even for an atypical sequence. -/
def MainPayoffStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → 0 < J → ∀ (v : ValidData g H J b) (σ : (gameB v).Strategy)
    (i : I) (a : A i) (w : SeqB A H J),
    givenSeq (b := b) inMain i w (fun t => F (gameB v) g (fun j => (σ j (t j)).mass) ⟨i,a⟩) =
      avg fun l : Fin (H+1) => G g i a (jointLaw (Q (play v σ)
        (pref w.1 (Nat.le_of_lt_succ l.isLt))))

def Committed (v : ValidData g H J b) (σ : (gameB v).Strategy) : Prop :=
  ∀ i a, σ i (.inr a) a.val = 1

/-- B10, lem:b_expected_payoff, eq:b_expected_payoff. -/
def ExpectedPayoffStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → 0 < J → ∀ (v : ValidData g H J b) (σ : (gameB v).Strategy),
    Committed v σ → ∀ (i : I) (a : A i) (w : SeqB A H J),
      (gameB v).interimPayoff σ i (.inl w) a =
        1 / (((H : ℝ) + 1) * (1 + omega b w)) * ∑ l : Fin (H+1),
          G g i a (jointLaw (Q (play v σ) (pref w.1 (Nat.le_of_lt_succ l.isLt))) +
            fun c => gridB I b (extend w.1 w.2 l c))

/-- B11. The terminal cumulative weights evaluate to a positive multiple of the interim payoff. -/
def TerminalPayoffStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → 0 < J → ∀ (v : ValidData g H J b) (σ : (gameB v).Strategy),
    Committed v σ → ∀ (i : I) (a : A i) (w : SeqB A H J),
      G g i a (X b (play v σ) (extend w.1 w.2)) =
        ((H : ℝ) + 1) * (1 + omega b w) * (gameB v).interimPayoff σ i (.inl w) a

/-- B12, eq:b_bne, both directions for arbitrary strategies in the retained type spaces. -/
def BneStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → 0 < J → ∀ (v : ValidData g H J b) (σ : (gameB v).Strategy),
    (gameB v).IsBNE σ ↔ Committed v σ ∧
      ∀ (i : I) (w : SeqB A H J) (a : A i), 0 < play v σ i w a →
        ∀ c, G g i c (X b (play v σ) (extend w.1 w.2)) ≤ G g i a (X b (play v σ) (extend w.1 w.2))

end KM.PartB
