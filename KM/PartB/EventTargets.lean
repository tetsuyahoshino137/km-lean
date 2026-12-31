import KM.PartB.PriorTargets

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
variable {H J : ℕ} {g : BaseGame I A} {b : ℝ}

def FiniteStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  ∀ v : ValidData g H J b, (gameB v).IsFinite

def OmegaStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < b → 0 < J →
  (∀ w : SeqB A H J, 0 ≤ omega b w ∧ omega b w ≤ 2 * (dimB A : ℝ) * b) ∧
  0 ≤ bigOmega A H J b ∧ bigOmega A H J b ≤ 2 * (Fintype.card I : ℝ) * dimB A * b

def NormalStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  ∀ (v : ValidData g H J b) (i : I) (w : SeqB A H J), typical b w →
    (gameB v).IsNormal g i (Sum.inl w)

def atypicalMass (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) :=
  ∑ w, if ∃ i, ¬typical b (w i) then rawPrior (SigB A J) H (fun _ : I => SigB A J) w else 0

def TailStatement (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) (b : ℝ) : Prop :=
  0 < Fintype.card I → 0 < b → 0 < J →
  atypicalMass A H J b ≤ (Fintype.card I : ℝ) * dimB A * widthB I ^ 2 / (4 * ((H : ℝ)+1) * b ^ 2)

def allTypical (t : StateB A H J b) : Prop := ∀ i, ∃ w, t i = Sum.inl w ∧ typical b w

def ElaborationStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → 0 < b → 0 < J → widthB I ^ 2 / (4 * b ^ 3) ≤ (H : ℝ) + 1 →
  ∀ v : ValidData g H J b,
    let r := (Fintype.card I : ℝ) * dimB A * b
    let p := (gameB v).prior.eventMass {t | allTypical (A := A) (b := b) (H := H) (J := J) t}
    (1 - r) / (1 + bigOmega A H J b) ≤ p ∧ 1 - 3 * r ≤ p ∧
    ∀ ε : ℝ, 3 * r ≤ ε → (gameB v).IsEpsilonElaboration g ε

/-- Conditional action probabilities under P for a type-profile event. -/
def onEvent (v : ValidData g H J b) (σ : (gameB v).Strategy)
    (B : StateB A H J b → Prop) (a : ActionProfile I A) :=
  (∑ t, if B t then priorB t * ∏ i, σ i (t i) (a i) else 0) /
    (∑ t, if B t then priorB t else 0)

def MainOutcomeStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → 0 < J →
  ∀ (v : ValidData g H J b) (σ : (gameB v).Strategy),
    mu (play v σ) Fin.elim0 = onEvent v σ isMain

def nu (v : ValidData g H J b) (σ : (gameB v).Strategy)
    (q : DiscreteProb (ActionProfile I A)) : ActionProfile I A → ℝ :=
  if 0 < bigOmega A H J b then onEvent v σ (fun t => ¬isMain t) else q.mass

def OutcomeStatement (g : BaseGame I A) (H J : ℕ) (b : ℝ) : Prop :=
  2 ≤ Fintype.card I → 0 < J →
  ∀ (v : ValidData g H J b) (σ : (gameB v).Strategy) (q : DiscreteProb (ActionProfile I A)),
    let Ω := bigOmega A H J b
    IsProbability (nu v σ q) ∧ ∀ a,
    (gameB v).outcomeMass σ a = 1 / (1+Ω) * mu (play v σ) Fin.elim0 a + Ω / (1+Ω) * nu v σ q a

end KM.PartB
