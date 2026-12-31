import KM.PartA.Decomposition
import KM.PartA.ComparisonTools
import KM.PartA.Matching
import KM.V3.MainTargets

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} {H J k : ℕ}

abbrev SigB (A : I → Type) (J : ℕ) := ActionProfile I A → Fin J
abbrev SeqTy (A : I → Type) (H J : ℕ) (i : I) := Obs (SigB A J) H (fun _ : I => SigB A J) i
abbrev SeqB (A : I → Type) (H J : ℕ) := Word (SigB A J) H × SigB A J
abbrev Policy (A : I → Type) (H J : ℕ) := ∀ i, SeqTy A H J i → DiscreteProb (A i)

variable [Fintype I] [∀ i, Fintype (A i)]

def widthB (I : Type) [Fintype I] : ℝ := 4 * (Fintype.card I : ℝ)
def gridB (I : Type) [Fintype I] (b : ℝ) (r : Fin J) := b + grid (widthB I) r
def dimB (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] := Fintype.card (ActionProfile I A)

def SignalStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (J : ℕ) (b : ℝ) : Prop :=
  0 < Fintype.card I → 0 < J →
  Function.Injective (gridB I b (J := J)) ∧
  (∀ r s : Fin J, gridB I b r - gridB I b s = ((r.val : ℝ) - s.val) * mesh (widthB I) J) ∧
  avg (fun r : Fin J => gridB I b r) = b ∧
  (∀ r : Fin J, |gridB I b r - b| ≤ widthB I / 2) ∧ Fintype.card (SigB A J) = J ^ dimB A

def DrawStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) [NeZero J] : Prop :=
  experimentStatement (SigB A J) H (fun _ : I => SigB A J)

def TypesStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) [NeZero J] : Prop :=
  conditionalTypesStatement (SigB A J) H (fun _ : I => SigB A J)

def mean (b : ℝ) (w : SeqB A H J) (c : ActionProfile I A) :=
  ((∑ l, gridB I b (w.1 l c)) + gridB I b (w.2 c)) / ((H : ℝ) + 1)

def typical (b : ℝ) (w : SeqB A H J) : Prop :=
  ∀ c, 0 ≤ mean b w c ∧ mean b w c ≤ 2 * b

def omega (b : ℝ) (w : SeqB A H J) :=
  if typical b w then ∑ c, mean b w c else 0

def bigOmega (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) :=
  ∑ _ : I, avg fun w : SeqB A H J => omega b w

def G (g : BaseGame I A) (i : I) (a : A i) (x : ActionProfile I A → ℝ) :=
  ∑ c, x c * g i (Function.update c i a)

def AverageStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) : Prop :=
  ∀ (σ : Policy A H J) {k : ℕ} (s : Word (SigB A J) k) (hk : k ≤ H) i a,
    Q σ s i a = (∑ w : SeqB A H J, if pref w.1 hk = s then σ i w a else 0) /
      Fintype.card (Word (SigB A J) (H-k) × SigB A J)

def X (b : ℝ) (σ : Policy A H J) (s : Word (SigB A J) k) (c : ActionProfile I A) :=
  ∑ l : Fin k, (jointLaw (Q σ (pref s (Nat.le_of_lt l.isLt))) c + gridB I b (s l c))

def CumulativeStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  ∀ σ : Policy A H J, (∀ c, X b σ Fin.elim0 c = 0) ∧
    ∀ {k : ℕ} (s : Word (SigB A J) k) z c,
      X b σ (extend s z) c = X b σ s c + jointLaw (Q σ s) c + gridB I b (z c)

def SharedStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) [NeZero J] : Prop :=
  decompositionStatement (SigB A J) H (fun _ : I => SigB A J) A

end KM.PartB
