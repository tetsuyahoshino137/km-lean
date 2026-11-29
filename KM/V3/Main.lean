import KM.FiniteBNE
import KM.V3.FixedBelief
import KM.V3.Constants
import KM.V3.Response
import KM.V3.ResponseBNE
import KM.V3.ZClose
import KM.V3.CompletionBounds
import KM.V3.OriginalPayoffs

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

namespace Prior.Data

theorem bneResponseStatement_proved (D : Prior.Data I A) : D.BNEResponseStatement :=
  D.bneResponse_of_originalPayoffs
    (lt_of_lt_of_le zero_lt_one (D.totalMass_ge_one D.totalMassStatement_proved))
    (responseStatement_proved D.b D.v) D.originalPayoffsStatement_proved

theorem zCloseStatement_proved (D : Prior.Data I A) : D.ZCloseStatement :=
  D.zClose_of_bneResponse (responseStatement_proved D.b D.v) (fun J h =>
    ({D with J := J, J_pos := h} : Prior.Data I A).bneResponseStatement_proved)

end Prior.Data

/-- Theorem 1, via the BNE response condition, comparison of noise paths,
decomposition of outcomes and the mass of all-original profiles. -/
theorem mainTheoremStatement_proved : MainTheoremStatement (I := I) (A := A) := by
  intro hI hA g hg ε hε ρ hρ
  obtain ⟨q, hq⟩ := fixedBeliefStatement_proved hA g hg
  obtain ⟨b,hb,hbhalf,hsmall⟩ := chooseConstantsStatement_proved (I := I) ε ρ hε hρ
  let initial : Prior.Data I A := ⟨g,q,b,1,1,hI,hA,hb,hbhalf,by decide,by decide⟩
  obtain ⟨N,hN⟩ := chooseNStatement_proved (A := A) (fLip b initial.v) (vBound g b) initial.nu initial.nu_pos
  let D : Prior.Data I A := {initial with N := N, N_pos := hN.1}
  let d := Real.sqrt (Fintype.card (Coord A))
  have hd : 0 < d := Real.sqrt_pos.2 (by exact_mod_cast D.coord_card_pos)
  let τ := ρ / (2*d)
  have hτ : 0 < τ := div_pos hρ (by positivity)
  obtain ⟨J₀,H⟩ := D.zCloseStatement_proved hq hN τ hτ
  let J := max 1 J₀
  have hJ : 0 < J := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  let E : Prior.Data I A := {D with J := J, J_pos := hJ}
  let hv := E.constructionStatement_proved.1
  let game := E.elaboration hv
  have hf : game.IsFinite := E.constructionStatement_proved.2 hv
  have hne : ∃ σ : game.Strategy, game.IsBNE σ := game.bne_exists_of_paper_actions hf hA
  have hclose := H J hJ (le_max_right ..) hv
  have hL : E.ProbLarge ≤ b^2 := E.probLarge_eq.trans_le
    (smallNoiseStatement_proved (A := A) b hA hb hbhalf N J hN.1 hJ).1
  let P := game.prior.eventMass E.originalEvent
  have hd₁ := E.diameterOneStatement_proved hv
  have hull : game.outcomeDiameter ≤ ρ/2+(1-P) := by
    apply csSup_le (game.outcomeDistances_nonempty hne)
    rintro _ ⟨σ,σ',hσ,hσ',rfl⟩
    apply (hd₁ σ σ').trans
    apply add_le_add_right
    haveI : Nonempty E.Small := E.small_nonempty hL
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    obtain ⟨ha,hb',hc,hd'⟩ := E.diameterTwoStatement_proved σ σ' x.val ρ hρ (hclose σ σ' hσ hσ' x.val)
    exact (ha.trans (hb'.trans hc.le)).trans (le_of_eq hd')
  have normed := E.normalStatement_proved hv
  have htail : 1 - P ≤ (3 * (Fintype.card I : ℝ) + 4)*b := le_trans normed.2.1 normed.2.2.le
  have hevent : E.originalEvent ⊆ {t : game.State | ∀ i, game.IsNormal g i (t i)} := by
    intro t ht i
    obtain ⟨o,ho⟩ := ht i
    rw [ho]
    exact normed.1 i o
  have hfinite : ∀ t : game.State, t ∈ E.originalEvent →
      ∀ i, game.IsNormal g i (t i) := fun _ ht => hevent ht
  have hprob : P ≤ game.prior.eventMass {t : game.State | ∀ i, game.IsNormal g i (t i)} := by
    letI : Fintype game.State := inferInstanceAs (Fintype E.Profile)
    change game.prior.eventMass E.originalEvent ≤ _
    simp only [DiscreteProb.eventMass, tsum_fintype]
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : t ∈ E.originalEvent
    · simp [ht, hfinite t ht]
    · simp only [if_neg ht]
      split_ifs <;> first | exact game.prior.nonneg t | rfl
  refine ⟨game,hf,⟨hε.le, by linarith [hsmall.trans_le (min_le_left ..)]⟩,hne,?_⟩
  apply hull.trans_lt
  linarith [hsmall.trans_le (min_le_right ε (ρ/2))]

end KM.V3
