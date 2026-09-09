import KM.FeedbackRealization
import KM.FeedbackIdealScores
import KM.MainParameterSelection
import KM.ActualNumeratorCompletion
import KM.SubsingletonPlayers

/-! The exact main target and its KM-robustness corollary. The proof
constructs the correction, analytic parameters, finite noise size, and
actual finite implementation sequence before selecting one elaboration. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace KM
open TimeAgentFeedback FeedbackIdealScores FeedbackRealization
local instance mainProofDecidableEq (U : Type*) : DecidableEq U := Classical.decEq U
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]

theorem outcome_determinacy [Nontrivial I]
    (hA : PaperActionHypothesis (I := I) (A := A)) (g : BaseGame I A)
    (hg : g ∉ exceptionalGames) : OutcomeDeterminacy g := by
  classical
  letI : ∀ i, Nontrivial (A i) := fun i =>
    Fintype.one_lt_card_iff_nontrivial.mp (by linarith [hA i])
  have hpairs : ∀ i, ∃ a b : A i, a ≠ b := fun i =>
    Fintype.one_lt_card_iff.mp (by linarith [hA i])
  choose high low hhigh using hpairs
  obtain ⟨κ₀,C,V,L,hκ₀,hC,hCκ,hV,hsupport,hL,hVL,hpoly,hideal⟩ :=
    generic_fixed_extension_ideal_scores g hg low
  intro ε hε ρ hρ
  obtain ⟨s,η,hs,hη,hsmall,ν,hν,N,hN,center,hD,hK,hcenter,hFE,hfeedback⟩ :=
    choose_main_parameters V hV hsupport L hκ₀ hC.le hε hρ
  have hd := hideal N hN (ν : ℝ) η s ν.coe_nonneg hη.le hs hsmall
  dsimp only at hd
  obtain ⟨hlam,hlam1,r,M,q,hrcont,hrprob,hsupp,hmix,hrank,hH,hmax,hM,hMbound,hqcont,hqprob,hencode⟩ := hd
  obtain ⟨E,ι,Λ,τ,err,hprops,hτ,herr,happrox⟩ := exists_noise_feedback_realization
    hN low high low hhigh g V (L : ℝ) (ν : ℝ) η s C L.coe_nonneg ν.coe_nonneg
    hη.le hs hC (maxActionCard I A) (fun i => actionCard_le_max i)
    M (fun c => (hM c).le) r q hrcont (fun c x => by
      convert hrprob c x using 1) hqcont hqprob hencode
  choose hfinite hinj hΛ hτpos hadded hprior hnormal hbne using hprops
  letI : ∀ l i, Finite ((E l).Types i) := fun l i => hfinite l i
  letI : ∀ l i, Fintype ((E l).Types i) := fun l i => Fintype.ofFinite ((E l).Types i)
  obtain ⟨l,hfin,hel,hbne,hweak,hstrict⟩ :=
    actual_time_agent_completion_from_uniform_numerators
      hN V (ν : ℝ) η (L : ℝ) s L.coe_nonneg ν.coe_nonneg hs g E ι hinj center Λ τ err
      (idealScores hN g V (ν : ℝ) η (GoodTypes.goodSet (L : ℝ) (ν : ℝ) s)
        (2*C*(s+2*η)) r low) hH hmax hΛ hτ herr hprior hnormal happrox
      hε hρ rfl (lt_min_iff.mp hK).1 (lt_min_iff.mp hD).1
      (lt_min_iff.mp hK).2 (lt_min_iff.mp hD).2 hadded hA hfeedback
  exact ⟨E l,hfin,hel,hbne,hstrict⟩

/-- The full finite-player statement includes the empty and singleton
player sets through their separately constructed complete-information game. -/
theorem mainTheoremStatement_proved : MainTheoremStatement (I := I) (A := A) := by
  intro hA g hg
  rcases subsingleton_or_nontrivial I with hs | hn
  · letI : Subsingleton I := hs
    exact SubsingletonPlayers.mainTheoremStatement_subsingleton hA g hg
  · letI : Nontrivial I := hn
    exact outcome_determinacy hA g hg

theorem corollaryStatement_proved : CorollaryStatement (I := I) (A := A) :=
  corollaryStatement_of_mainTheoremStatement mainTheoremStatement_proved

#print axioms outcome_determinacy
#print axioms mainTheoremStatement_proved
#print axioms corollaryStatement_proved
end KM
