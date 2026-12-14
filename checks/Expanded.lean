import KM

noncomputable section
open MeasureTheory Classical
namespace KM.V3.IndependentAudit

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

theorem main_expanded (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (g : BaseGame I A)
    (hg : ¬∃ i, ∃ a a' : A i, a ≠ a' ∧ ∀ p : ActionProfile I A,
      g i (Function.update p i a) = g i (Function.update p i a'))
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ E : Elaboration I A, (∀ i, Finite (E.Types i)) ∧
      (0 ≤ ε ∧ 1 - ε ≤ E.prior.eventMass {t | ∀ i, E.IsNormal g i (t i)}) ∧
      (∃ σ : E.Strategy, E.IsBNE σ) ∧ sSup {r : ℝ | ∃ σ σ' : E.Strategy,
        E.IsBNE σ ∧ E.IsBNE σ' ∧ r = tv (E.outcomeMass σ) (E.outcomeMass σ')} < ρ :=
  KM.Nested.mainTheoremStatement_proved hI hA g hg ε hε ρ hρ

theorem null_expanded [∀ i, Nonempty (A i)] :
    volume {g : BaseGame I A | ∃ i, ∃ a a' : A i, a ≠ a' ∧ ∀ p : ActionProfile I A,
      g i (Function.update p i a) = g i (Function.update p i a')} = 0 :=
  nullStatement_proved

#print main_expanded
#print null_expanded
#print KM.Elaboration.IsNormal
#print KM.Elaboration.IsBNE
#print KM.Elaboration.interimPayoff
#print KM.Elaboration.outcomeMass
#print KM.tv
end KM.V3.IndependentAudit
