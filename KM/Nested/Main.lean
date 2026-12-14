import KM.Nested.Conclusion
import KM.FiniteBNE

/-! Assembly of Theorem 1 for the nested construction. -/
noncomputable section
namespace KM.Nested
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

theorem mainTheoremStatement_proved : KM.V3.MainTheoremStatement (I := I) (A := A) := by
  intro hI hA g hg ε hε ρ hρ
  obtain ⟨b,hb,hr,N,hN,hc,J,hJ,hl⟩ := parametersStatement_proved A ε ρ hε hρ
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero J := ⟨hJ.ne'⟩
  obtain ⟨E,hfin⟩ := finite_experiment A N J b g
  have hex := E.game.bne_exists_of_paper_actions hfin hA
  obtain ⟨he,hsmall⟩ := lt_min_iff.mp hr
  obtain ⟨hbad,hbound⟩ := normalBoundStatement_proved A N J hN hJ b hb hc g E
  obtain ⟨hsup,hstrict⟩ := diameterStatement_proved A hI g hg N J hN hJ b ρ hb hρ
    hsmall hl E hex
  exact ⟨E.game,hfin,⟨hε.le, by linarith only [hbad,hbound,he]⟩,hex,hsup.trans_lt hstrict⟩

end KM.Nested
