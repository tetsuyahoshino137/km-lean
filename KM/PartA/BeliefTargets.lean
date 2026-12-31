import KM.PartA.ElaborationTargets

noncomputable section
open Classical
namespace KM.PartA

variable {I : Type} {A : I → Type} {H J k : ℕ}

def observed (w : Word (Sig A J) (H+1)) (i : I) : Ty A H J i :=
  (pref w (Nat.le_succ H), fun b => w (Fin.last H) ⟨i,b⟩)

variable [Fintype I] [∀ i, Fintype (A i)]
variable {g : BaseGame I A} {W : ℝ} (v : ValidData g W H J)

/-- Joint mass of the observation u and the length l in the experiment. -/
def lengthObs (i : I) (u : Ty A H J i) (l : Fin (H+1)) : ℝ :=
  (∑ t, if t i = u then rawGiven (Sig A J) H (Priv A J) l t else 0) / ((H : ℝ)+1)

def posterior (i : I) (u : Ty A H J i) (l : Fin (H+1)) : ℝ :=
  lengthObs i u l / (gameA g W H J v).marginal i u

/-- P6, eq:a_posterior. -/
def PosteriorStatement (g : BaseGame I A) (W : ℝ) (H J : ℕ) : Prop :=
  0 < J → ∀ (v : ValidData g W H J) (i : I) (u : Ty A H J i) (l : Fin (H+1)),
    posterior v i u l = 1 / ((H : ℝ)+1)

variable (σ : ∀ i, Ty A H J i → DiscreteProb (A i))

/-- Product conditional on one complete type profile. -/
def oppPlay (i : I) (a : ∀ j : {j : I // j ≠ i}, A j) (t : ∀ j, Ty A H J j) : ℝ :=
  ∏ j : {j : I // j ≠ i}, σ j (t j) (a j)

/-- Conditional distribution of opponents' play from the prior of the experiment. -/
def belief (i : I) (u : Ty A H J i) (a : ∀ j : {j : I // j ≠ i}, A j) : ℝ :=
  (∑ t, if t i = u then rawPrior (Sig A J) H (Priv A J) t * oppPlay σ i a t else 0) /
    (gameA g W H J v).marginal i u

/-- P7, eq:a_belief. -/
def BeliefStatement (g : BaseGame I A) (W : ℝ) (H J : ℕ) : Prop :=
  0 < J → ∀ (v : ValidData g W H J) (σ : (gameA g W H J v).Strategy)
    (i : I) (u : Ty A H J i) (a : (gameA g W H J v).OpponentAction i),
    belief v σ i u a =
      avg fun l : Fin (H+1) => ∏ j : {j : I // j ≠ i},
        Q σ (pref u.1 (Nat.le_of_lt_succ l.isLt)) j (a j)

/-- The sum up to the current length, including the last entry at full length. -/
def X (s : Word (Sig A J) k) (d : Σ i, A i) : ℝ :=
  ∑ l : Fin k, (F (gameA g W H J v) g (Q σ (pref s (Nat.le_of_lt l.isLt))) d +
    grid W (s l d))

/-- P8, lem:a_expected_payoff. -/
def ExpectedPayoffStatement (g : BaseGame I A) (W : ℝ) (H J : ℕ) : Prop :=
  0 < J → ∀ (v : ValidData g W H J) (σ : (gameA g W H J v).Strategy)
    (i : I) (b : A i) (w : Word (Sig A J) (H+1)),
    (gameA g W H J v).interimPayoff σ i (observed w i) b =
      avg fun l : Fin (H+1) =>
        F (gameA g W H J v) g (Q σ (pref w (Nat.le_of_lt l.isLt))) ⟨i,b⟩ +
          grid W (w l ⟨i,b⟩)

/-- P9, eq:a_cumulative and terminal identity. -/
def CumulativeStatement (g : BaseGame I A) (W : ℝ) (H J : ℕ) : Prop :=
  0 < J → ∀ (v : ValidData g W H J) (σ : (gameA g W H J v).Strategy),
    (∀ (s : Word (Sig A J) 0) d, X v σ s d = 0) ∧
    (∀ {k : ℕ} (s : Word (Sig A J) k), k ≤ H → ∀ z d,
      X v σ (extend s z) d =
        X v σ s d + F (gameA g W H J v) g (Q σ s) d + grid W (z d)) ∧
    (∀ (w : Word (Sig A J) (H+1)) i b, X v σ w ⟨i,b⟩ =
      ((H : ℝ)+1) * (gameA g W H J v).interimPayoff σ i (observed w i) b)

/-- P10, eq:a_bne, for every strategy profile. -/
def BneStatement (g : BaseGame I A) (W : ℝ) (H J : ℕ) : Prop :=
  0 < J → ∀ (v : ValidData g W H J) (σ : (gameA g W H J v).Strategy),
    (gameA g W H J v).IsBNE σ ↔
      ∀ (i : I) (w : Word (Sig A J) (H+1)) (b : A i), 0 < σ i (observed w i) b →
        ∀ c, X v σ w ⟨i,c⟩ ≤ X v σ w ⟨i,b⟩

/-- P11, conditioning on the empty word. -/
def EmptyOutcomeStatement (g : BaseGame I A) (W : ℝ) (H J : ℕ) : Prop :=
  0 < J → ∀ (v : ValidData g W H J) (σ : (gameA g W H J v).Strategy) (s : Word (Sig A J) 0),
    mu σ s = (gameA g W H J v).outcomeMass σ

end KM.PartA
