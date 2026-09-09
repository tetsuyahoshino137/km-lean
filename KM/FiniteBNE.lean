import KM.Model
import KM.FeedbackExistence

/-! Nonemptiness of BNE in the actual finite elaboration model,
260908main5.tex line 104. No equilibrium-existence hypothesis is used.
The general continuous-evaluation existence theorem is applied to the
finite set of existing player-type coordinates, without adding players to E. -/

noncomputable section
open scoped BigOperators
namespace KM.Elaboration

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
local instance finiteBNEDecidableEq : DecidableEq I := Classical.decEq I

abbrev TypeCoordinate (E : Elaboration I A) := (i : I) × E.Types i

abbrev CoordinateAction (E : Elaboration I A) (c : E.TypeCoordinate) := A c.1

section FiniteTypes
variable (E : Elaboration I A) [∀ i, Fintype (E.Types i)]

def strategyFromSimplexes (x : FeedbackExistence.strategySet E.CoordinateAction) : E.Strategy :=
  fun i tᵢ =>
    { mass := x.val ⟨i, tᵢ⟩
      nonneg := (x.property ⟨i, tᵢ⟩).1
      summable_mass := (hasSum_fintype _).summable
      total := by simpa only [tsum_fintype] using (x.property ⟨i, tᵢ⟩).2 }

def simplexesFromStrategy (σ : E.Strategy) :
    FeedbackExistence.strategySet E.CoordinateAction :=
  ⟨fun c => (σ c.1 c.2).mass, fun c =>
    ⟨(σ c.1 c.2).nonneg, (σ c.1 c.2).finite_total⟩⟩

/-- An actual bijection of the model's behavioral strategies and the
finite product of simplexes used in the fixed-point argument. -/
def strategyEquivSimplexes : E.Strategy ≃ FeedbackExistence.strategySet E.CoordinateAction where
  toFun := E.simplexesFromStrategy
  invFun := E.strategyFromSimplexes
  left_inv σ := by
    funext i tᵢ
    rfl
  right_inv x := Subtype.ext rfl

/-- All typewise pure-action payoff maps are continuous on the finite
behavioral strategy polytope: the prior is fixed before strategies vary. -/
theorem continuous_interim_from_simplexes (i : I) (tᵢ : E.Types i) (b : A i) :
    Continuous (fun x : FeedbackExistence.strategySet E.CoordinateAction =>
      E.interimPayoff (E.strategyFromSimplexes x) i tᵢ b) := by
  classical
  unfold interimPayoff
  simp only [tsum_fintype]
  apply Continuous.div_const
  apply continuous_finset_sum
  intro t _
  unfold interimNumerator
  by_cases ht : t i = tᵢ
  · simp only [if_pos ht]
    apply Continuous.mul continuous_const
    unfold payoffAtState
    apply continuous_finset_sum
    intro a _
    apply Continuous.mul _ continuous_const
    apply continuous_finset_prod
    intro j _
    change Continuous (fun x : FeedbackExistence.strategySet E.CoordinateAction =>
      x.val ⟨j, t j⟩ (a j))
    exact (continuous_apply (a j)).comp
      ((continuous_apply (⟨j, t j⟩ : E.TypeCoordinate)).comp continuous_subtype_val)
  · simp only [if_neg ht]
    exact continuous_const

theorem bne_exists_of_fintype [∀ i, Nonempty (A i)] :
    ∃ σ : E.Strategy, E.IsBNE σ := by
  let payoffVector : FeedbackExistence.strategySet E.CoordinateAction →
      ∀ c : E.TypeCoordinate, E.CoordinateAction c → ℝ :=
    fun x c b => E.interimPayoff (E.strategyFromSimplexes x) c.1 c.2 b
  have hw : Continuous payoffVector := by
    apply continuous_pi
    intro c
    apply continuous_pi
    intro b
    exact E.continuous_interim_from_simplexes c.1 c.2 b
  obtain ⟨x, hx⟩ := FeedbackExistence.continuous_evaluation_equilibrium payoffVector hw
  refine ⟨E.strategyFromSimplexes x, ?_⟩
  intro i tᵢ b hb d
  exact hx ⟨i, tᵢ⟩ b hb d

end FiniteTypes

/-- Every finite elaboration has a BNE when each original action set is
nonempty, as follows from the manuscript's |A_i|≥2 hypothesis. -/
theorem bne_exists [∀ i, Nonempty (A i)] (E : Elaboration I A)
    (hfinite : E.IsFinite) : ∃ σ : E.Strategy, E.IsBNE σ := by
  letI : ∀ i, Finite (E.Types i) := hfinite
  letI : ∀ i, Fintype (E.Types i) := fun i => Fintype.ofFinite (E.Types i)
  exact E.bne_exists_of_fintype

/-- Exact paper scope: nonemptiness is derived from the stated cardinalities. -/
theorem bne_exists_of_paper_actions (E : Elaboration I A) (hfinite : E.IsFinite)
    (hA : ∀ i, 2 ≤ Fintype.card (A i)) : ∃ σ : E.Strategy, E.IsBNE σ := by
  letI : ∀ i, Nonempty (A i) := fun i => Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (hA i))
  exact E.bne_exists hfinite

#print axioms bne_exists
#print axioms bne_exists_of_paper_actions
end KM.Elaboration
