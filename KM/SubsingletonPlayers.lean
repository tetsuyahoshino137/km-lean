import KM.OnePlayer
import KM.FiniteBNE

/-! The degenerate player-set cases of the exact target: any subsingleton
finite player type, including the empty type. This avoids identifying an
arbitrary one-player index type with Unit without a proof. -/
noncomputable section
namespace KM
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance subsingletonPlayersDecidableEq : DecidableEq I := Classical.decEq I

/-- The actual complete-information elaboration with one type per player. -/
def completeInformation (g : BaseGame I A) : Elaboration I A where
  Types := fun _ => Unit
  countable_types := fun _ => inferInstance
  prior := OnePlayer.pointMass (fun _ => ())
  positive_marginal := by
    intro i ti
    cases ti
    simp [typeMarginal,DiscreteProb.eventMass,OnePlayer.pointMass,tsum_fintype]
  payoff := fun i a _ => g i a
  payoff_bounded := by
    refine ⟨∑ i, ∑ a, |g i a|,by positivity,?_⟩
    intro i a t
    exact (Finset.single_le_sum (f := fun a => |g i a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun i => ∑ a, |g i a|) (fun i _ => by positivity) (Finset.mem_univ i))

theorem completeInformation_normal (g : BaseGame I A) (i : I) (ti : Unit) :
    (completeInformation g).IsNormal g i ti := fun _ _ _ _ => rfl

theorem completeInformation_epsilon (g : BaseGame I A) {ε : ℝ} (hε : 0 ≤ ε) :
    (completeInformation g).IsEpsilonElaboration g ε := by
  refine ⟨hε,?_⟩
  have he : {t : (completeInformation g).State | ∀ i, (completeInformation g).IsNormal g i (t i)} = Set.univ := by
    ext t; simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true]; exact fun i => completeInformation_normal g i (t i)
  rw [he]
  simp only [DiscreteProb.eventMass,Set.mem_univ,if_true]
  rw [(completeInformation g).prior.total]
  linarith

namespace SubsingletonPlayers
variable [Subsingleton I]

def actionAt (i : I) (b : A i) : ActionProfile I A := fun j => by
  have h : i = j := Subsingleton.elim i j
  exact h ▸ b

@[simp] theorem actionAt_self (i : I) (b : A i) : actionAt i b i = b := by simp [actionAt]

theorem actionAt_ext (i : I) (a : ActionProfile I A) : actionAt i (a i) = a := by
  funext j
  have h : j = i := Subsingleton.elim j i
  subst j
  exact actionAt_self i (a i)

theorem completeInformation_interim (g : BaseGame I A) (σ : (completeInformation g).Strategy)
    (i : I) (ti : Unit) (b : A i) :
    (completeInformation g).interimPayoff σ i ti b = g i (actionAt i b) := by
  classical
  letI : IsEmpty {j : I // j ≠ i} := ⟨fun j => j.property (Subsingleton.elim _ _)⟩
  have hi (a : (completeInformation g).OpponentAction i) :
      (completeInformation g).insertAction i b a = actionAt i b := by
    funext j
    have h : j = i := Subsingleton.elim _ _
    subst j
    simp [Elaboration.insertAction]
  have hp (t : (completeInformation g).State) :
      (completeInformation g).payoffAtState σ i b t = g i (actionAt i b) := by
    simp only [Elaboration.payoffAtState,hi]
    change (∑ a : (completeInformation g).OpponentAction i,
      (∏ j : {j : I // j ≠ i}, σ j (t j) (a j))*g i (actionAt i b)) = _
    simp
  cases ti
  simp only [Elaboration.interimPayoff,Elaboration.interimNumerator,hp]
  simp [Elaboration.marginal,
    typeMarginal,DiscreteProb.eventMass,completeInformation,OnePlayer.pointMass,tsum_fintype]

theorem generic_payoff_injective (g : BaseGame I A) (hg : g ∉ exceptionalGames) (i : I) :
    Function.Injective (fun b : A i => g i (actionAt i b)) := by
  classical
  letI : IsEmpty {j : I // j ≠ i} := ⟨fun j => j.property (Subsingleton.elim _ _)⟩
  intro a b hab
  by_contra hne
  apply (generic_local_exclusions hg i).2
  let row := Fintype.equivFin (A i)
  let opp : OpponentProfile A i := default
  let col := Fintype.equivFin (OpponentProfile A i)
  have he (b : A i) : combineAction i b opp = actionAt i b := by
    funext j
    have hj : j = i := Subsingleton.elim _ _
    subst j
    simp [combineAction]
  refine ⟨row a,row b,fun h => hne (row.injective h),col opp,?_⟩
  simpa only [gameMatrix,row,col,Equiv.symm_apply_apply,he] using hab

theorem completeInformation_outcome (g : BaseGame I A) (σ : (completeInformation g).Strategy)
    (a : ActionProfile I A) : (completeInformation g).outcomeMass σ a = ∏ i, σ i () (a i) := by
  classical
  simp [Elaboration.outcomeMass,completeInformation,OnePlayer.pointMass,tsum_fintype]

theorem bne_action_mass (g : BaseGame I A) (b : ∀ i, A i)
    (hb : ∀ i a, a ≠ b i → g i (actionAt i a) < g i (actionAt i (b i)))
    (σ : (completeInformation g).Strategy) (hσ : (completeInformation g).IsBNE σ)
    (i : I) (a : A i) : σ i () a = OnePlayer.pointMass (b i) a := by
  classical
  have hz : ∀ c, c ≠ b i → σ i () c = 0 := by
    intro c hc
    by_contra hne
    have hp : 0 < σ i () c := lt_of_le_of_ne ((σ i ()).nonneg c) (Ne.symm hne)
    have h := hσ i () c hp (b i)
    rw [completeInformation_interim,completeInformation_interim] at h
    exact (not_lt_of_ge h) (hb i c hc)
  have hs : (∑ c, σ i () c) = σ i () (b i) := by
    apply Finset.sum_eq_single (b i)
    · intro c _ hc; exact hz c hc
    · simp
  have ho : σ i () (b i) = 1 := hs.symm.trans (σ i ()).finite_total
  by_cases ha : a = b i
  · subst a; simpa [OnePlayer.pointMass] using ho
  · simpa [OnePlayer.pointMass,ha] using hz a ha

theorem outcomeDeterminacy_of_unique_max (g : BaseGame I A)
    (hA : PaperActionHypothesis (I := I) (A := A)) (b : ∀ i, A i)
    (hb : ∀ i a, a ≠ b i → g i (actionAt i a) < g i (actionAt i (b i))) :
    OutcomeDeterminacy g := by
  classical
  have hfinite : (completeInformation g).IsFinite := fun _ => inferInstanceAs (Finite Unit)
  obtain ⟨σ₀,hσ₀⟩ := (completeInformation g).bne_exists_of_paper_actions hfinite hA
  have he (σ σ' : (completeInformation g).Strategy)
      (hσ : (completeInformation g).IsBNE σ) (hσ' : (completeInformation g).IsBNE σ') :
      (completeInformation g).outcomeMass σ = (completeInformation g).outcomeMass σ' := by
    funext a
    rw [completeInformation_outcome,completeInformation_outcome]
    apply Finset.prod_congr rfl
    intro i _
    rw [bne_action_mass g b hb σ hσ i (a i),bne_action_mass g b hb σ' hσ' i (a i)]
  have hd : (completeInformation g).outcomeDistances = {0} := by
    ext r
    constructor
    · rintro ⟨σ,σ',hσ,hσ',rfl⟩
      rw [he σ σ' hσ hσ',tv_self]
      exact Set.mem_singleton 0
    · intro hr
      have hr₀ : r = 0 := Set.mem_singleton_iff.mp hr
      subst r
      exact ⟨σ₀,σ₀,hσ₀,hσ₀,(tv_self _).symm⟩
  intro ε hε ρ hρ
  refine ⟨completeInformation g,hfinite,completeInformation_epsilon g hε.le,⟨σ₀,hσ₀⟩,?_⟩
  simpa only [Elaboration.outcomeDiameter,hd,csSup_singleton] using hρ

/-- All finite player sets with at most one member, including no players.
The original generic exclusion and action hypotheses are retained. -/
theorem mainTheoremStatement_subsingleton : MainTheoremStatement (I := I) (A := A) := by
  classical
  intro hA g hg
  letI : ∀ i, Nonempty (A i) := fun i => Fintype.card_pos_iff.mp (by linarith [hA i])
  have hm (i : I) : ∃ b : A i, ∀ c, g i (actionAt i c) ≤ g i (actionAt i b) := by
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image Finset.univ
      (fun b : A i => g i (actionAt i b)) Finset.univ_nonempty
    exact ⟨b,fun c => hmax c (Finset.mem_univ c)⟩
  choose b hb using hm
  apply outcomeDeterminacy_of_unique_max g hA b
  intro i c hc
  exact lt_of_le_of_ne (hb i c) (fun he => hc (generic_payoff_injective g hg i he))

theorem corollaryStatement_subsingleton : CorollaryStatement (I := I) (A := A) :=
  corollaryStatement_of_mainTheoremStatement mainTheoremStatement_subsingleton

#print axioms mainTheoremStatement_subsingleton
#print axioms corollaryStatement_subsingleton

end SubsingletonPlayers
end KM
