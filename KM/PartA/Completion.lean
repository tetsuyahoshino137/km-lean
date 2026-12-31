import KM.PartA.Induction
import KM.PartA.Elaboration
import KM.FiniteBNE

noncomputable section
open Classical
namespace KM.PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- First fix the number of observations independently of the mesh. -/
theorem choose_length (B : ℝ) : ∃ H : ℕ, 2 ≤ H+1 ∧ B ≤ (H : ℝ)+1 := by
  obtain ⟨H,h⟩ := exists_nat_gt (max 0 (B-1))
  have ht : 0 < H := by exact_mod_cast (max_lt_iff.mp h).1
  exact ⟨H, by omega, by linarith [(max_lt_iff.mp h).2]⟩

theorem choose_grid (A : I → Type) [∀ i, Fintype (A i)] (H : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ J : ℕ, 0 < J ∧ (2 * (Fintype.card I : ℝ)) ^ (H+1) * alpha A (H+1) J < ρ := by
  let B := (2 * (Fintype.card I : ℝ)) ^ (H+1) * (dimA A : ℝ) * (2 * ((H+1 : ℕ) : ℝ) + 1)
  obtain ⟨J,hJ⟩ := exists_nat_gt (B / ρ)
  have h : (0 : ℝ) < J := lt_of_le_of_lt (by unfold B; positivity) hJ
  refine ⟨J, by exact_mod_cast h, ?_⟩
  rw [alpha, ← mul_div_assoc, ← mul_assoc]
  exact (div_lt_iff₀ h).mpr (((div_lt_iff₀ hρ).mp hJ).trans_eq (mul_comm _ _))

/-- P21. One bound for the entire set of distances, including its supremum. -/
theorem mainTheoremAStatement_proved : MainTheoremAStatement (A := A) := by
  intro hI hA g ε hε η hη ρ hρ
  have hw := (widthStatement_proved g hI hA).1
  obtain ⟨H, _hN, hH⟩ := choose_length ((dimA A : ℝ) * width g ^ 2 / (4 * ε * η ^ 2))
  obtain ⟨J,hJ,hfine⟩ := choose_grid A H ρ hρ
  letI : NeZero J := ⟨hJ.ne'⟩
  let v := constructionStatement_proved g (width g) H J hJ
  let E := gameA g (width g) H J v
  have ha (i : I) : Nonempty (A i) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) (hA i))
  obtain ⟨hfin,_,_,hclose⟩ := elaborationStatement_proved g (width g) H J ha hw hJ v
  have hex := E.bne_exists_of_paper_actions hfin hA
  refine ⟨E,hfin,hclose ε η hε hη hH,hex,lt_of_le_of_lt ?_ hfine⟩
  apply csSup_le (E.outcomeDistances_nonempty hex)
  rintro _ ⟨σ,τ,hσ,hτ,rfl⟩
  exact outcomeBoundStatement_proved hI hA g H J v σ τ hσ hτ

end KM.PartA
