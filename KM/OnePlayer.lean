import KM.Targets

/-! The actual one-player case of 260908main5.tex, line 763.
The scope is `I = Unit`, with an arbitrary nonempty finite action type.
No generic Nash existence theorem is assumed. -/

noncomputable section
open scoped BigOperators

namespace KM.OnePlayer

variable {B : Type} [Fintype B] [Nonempty B]

local instance onePlayerDecidableEq : DecidableEq Unit := Classical.decEq Unit

abbrev Game (B : Type) := BaseGame Unit (fun _ => B)

def pointMass {Ω : Type} [Fintype Ω] (ω : Ω) : DiscreteProb Ω := by
  classical
  refine ⟨fun x => if x = ω then 1 else 0, ?_, (hasSum_fintype _).summable, ?_⟩
  · intro x
    dsimp only
    split_ifs <;> norm_num
  · rw [tsum_fintype]
    simp

/-- The complete-information game itself, with exactly one type. -/
def oneType (g : Game B) : Elaboration Unit (fun _ => B) where
  Types := fun _ => Unit
  countable_types := fun _ => inferInstance
  prior := pointMass (fun _ => ())
  positive_marginal := by
    intro i tᵢ
    cases i
    cases tᵢ
    simp [typeMarginal, DiscreteProb.eventMass, pointMass, tsum_fintype]
  payoff := fun i a _ => g i a
  payoff_bounded := by
    refine ⟨∑ a, |g () a|, Finset.sum_nonneg (fun a _ => abs_nonneg _), ?_⟩
    intro i a t
    cases i
    exact Finset.single_le_sum (f := fun a => |g () a|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ a)

theorem oneType_finite (g : Game B) : (oneType g).IsFinite :=
  fun _ => (show Finite Unit from inferInstance)

theorem oneType_normal (g : Game B) (i : Unit) (tᵢ : (oneType g).Types i) :
    (oneType g).IsNormal g i tᵢ := by
  intro t _ _ a
  rfl

theorem oneType_epsilon (g : Game B) {ε : ℝ} (hε : 0 ≤ ε) :
    (oneType g).IsEpsilonElaboration g ε := by
  refine ⟨hε, ?_⟩
  have hnormal : {t : (oneType g).State |
      ∀ i, (oneType g).IsNormal g i (t i)} = Set.univ := by
    ext t
    simp [oneType_normal]
  rw [hnormal]
  change 1 - ε ≤ (oneType g).prior.eventMass Set.univ
  simp only [DiscreteProb.eventMass, Set.mem_univ, if_true]
  rw [(oneType g).prior.total]
  linarith

def pureStrategy (g : Game B) (b : B) : (oneType g).Strategy :=
  fun _ _ => pointMass b

private instance emptyOpponents : IsEmpty {j : Unit // j ≠ ()} :=
  ⟨fun ⟨j, h⟩ => h (Subsingleton.elim _ _)⟩

theorem oneType_interim (g : Game B) (σ : (oneType g).Strategy) (b : B) :
    (oneType g).interimPayoff σ () () b = g () (fun _ => b) := by
  simp [Elaboration.interimPayoff, Elaboration.interimNumerator,
    Elaboration.payoffAtState, Elaboration.marginal, typeMarginal,
    DiscreteProb.eventMass, oneType, pointMass, tsum_fintype]
  congr 1
  funext i
  cases i
  simp [Elaboration.insertAction]

theorem oneType_outcome (g : Game B) (σ : (oneType g).Strategy)
    (a : ActionProfile Unit (fun _ => B)) :
    (oneType g).outcomeMass σ a = σ () () (a ()) := by
  simp [Elaboration.outcomeMass, oneType, pointMass, tsum_fintype]

theorem pureStrategy_isBNE (g : Game B) (b : B)
    (hb : ∀ c, g () (fun _ => c) ≤ g () (fun _ => b)) :
    (oneType g).IsBNE (pureStrategy g b) := by
  classical
  intro i tᵢ c hc d
  cases i
  cases tᵢ
  have hcb : c = b := by
    by_contra h
    simpa [pureStrategy, pointMass, h] using hc
  subst c
  rw [oneType_interim, oneType_interim]
  exact hb d

/-- Strictness of the unique maximum forces every BNE to concentrate there. -/
theorem bne_action_mass (g : Game B) (b : B)
    (hb : ∀ c, c ≠ b → g () (fun _ => c) < g () (fun _ => b))
    (σ : (oneType g).Strategy) (hσ : (oneType g).IsBNE σ) (c : B) :
    σ () () c = (pointMass b) c := by
  classical
  have hzero : ∀ d, d ≠ b → σ () () d = 0 := by
    intro d hd
    by_contra hne
    have hpos : 0 < σ () () d :=
      lt_of_le_of_ne ((σ () ()).nonneg d) (Ne.symm hne)
    have h := hσ () () d hpos b
    rw [oneType_interim, oneType_interim] at h
    exact (not_lt_of_ge h) (hb d hd)
  have hsum : (∑ d, σ () () d) = σ () () b := by
    apply Finset.sum_eq_single b
    · intro d _ hd
      exact hzero d hd
    · simp
  have hone : σ () () b = 1 := hsum.symm.trans (σ () ()).finite_total
  by_cases hcb : c = b
  · subst c
    simpa [pointMass] using hone
  · simpa [pointMass, hcb] using hzero c hcb

theorem bne_outcome_eq_pure (g : Game B) (b : B)
    (hb : ∀ c, c ≠ b → g () (fun _ => c) < g () (fun _ => b))
    (σ : (oneType g).Strategy) (hσ : (oneType g).IsBNE σ) :
    (oneType g).outcomeMass σ = (oneType g).outcomeMass (pureStrategy g b) := by
  funext a
  rw [oneType_outcome, oneType_outcome]
  exact bne_action_mass g b hb σ hσ (a ())

theorem outcomeDeterminacy_of_unique_max (g : Game B) (b : B)
    (hb : ∀ c, c ≠ b → g () (fun _ => c) < g () (fun _ => b)) :
    OutcomeDeterminacy g := by
  classical
  have hmax : ∀ c, g () (fun _ => c) ≤ g () (fun _ => b) := by
    intro c
    by_cases hcb : c = b
    · simp [hcb]
    · exact (hb c hcb).le
  have hBNE := pureStrategy_isBNE g b hmax
  have hdist : (oneType g).outcomeDistances = {0} := by
    ext r
    constructor
    · rintro ⟨σ, σ', hσ, hσ', rfl⟩
      rw [bne_outcome_eq_pure g b hb σ hσ, bne_outcome_eq_pure g b hb σ' hσ', tv_self]
      exact Set.mem_singleton 0
    · intro hr
      have hr0 : r = 0 := Set.mem_singleton_iff.mp hr
      subst r
      refine ⟨pureStrategy g b, pureStrategy g b, hBNE, hBNE, ?_⟩
      exact (tv_self _).symm
  intro ε hε ρ hρ
  refine ⟨oneType g, oneType_finite g, oneType_epsilon g hε.le,
    ⟨pureStrategy g b, hBNE⟩, ?_⟩
  simpa [Elaboration.outcomeDiameter, hdist] using hρ

theorem generic_payoff_injective (g : Game B) (hg : g ∉ exceptionalGames) :
    Function.Injective (fun b : B => g () (fun _ => b)) := by
  classical
  intro a b hab
  by_contra hne
  have hgeneric := (generic_local_exclusions hg ()).2
  apply hgeneric
  let row := Fintype.equivFin B
  let opp : OpponentProfile (fun _ : Unit => B) () := default
  let col := Fintype.equivFin (OpponentProfile (fun _ : Unit => B) ())
  refine ⟨row a, row b, (fun h => hne (row.injective h)), col opp, ?_⟩
  have hcombine (d : B) : combineAction () d opp = (fun _ => d) := by
    funext i
    cases i
    simp [combineAction]
  simpa [gameMatrix, row, col, hcombine] using hab

/-- The one-player special case is proved directly from the manuscript's
actual exceptional set, without an unproved mathematical hypothesis. -/
theorem outcomeDeterminacy_generic (g : Game B) (hg : g ∉ exceptionalGames) :
    OutcomeDeterminacy g := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ
    (fun b : B => g () (fun _ => b)) Finset.univ_nonempty
  apply outcomeDeterminacy_of_unique_max g b
  intro c hcb
  exact lt_of_le_of_ne (hb c (Finset.mem_univ c))
    (fun h => hcb (generic_payoff_injective g hg h))

theorem atMostOneRobust_generic (g : Game B) (hg : g ∉ exceptionalGames) :
    Set.Subsingleton {a : ActionProfile Unit (fun _ => B) | KMRobust g a} :=
  atMostOneRobust_of_outcomeDeterminacy g (outcomeDeterminacy_generic g hg)

omit [Nonempty B] in
/-- The manuscript's exact cardinality hypothesis is retained in this
one-player specialization of the complete main-theorem statement. -/
theorem mainTheoremStatement_unit :
    MainTheoremStatement (I := Unit) (A := fun _ => B) := by
  intro hA g hg
  have hcard : 0 < Fintype.card B := lt_of_lt_of_le (by norm_num) (hA ())
  letI : Nonempty B := Fintype.card_pos_iff.mp hcard
  exact outcomeDeterminacy_generic g hg

omit [Nonempty B] in
theorem corollaryStatement_unit :
    CorollaryStatement (I := Unit) (A := fun _ => B) :=
  corollaryStatement_of_mainTheoremStatement mainTheoremStatement_unit

#print axioms outcomeDeterminacy_generic
#print axioms atMostOneRobust_generic
#print axioms mainTheoremStatement_unit
#print axioms corollaryStatement_unit

end KM.OnePlayer
