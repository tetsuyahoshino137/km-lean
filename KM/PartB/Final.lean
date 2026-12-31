import KM.PartB.Comparison
import KM.PartB.Elaboration
import KM.PartB.Completion
import KM.PartB.Outcome

/-! From the unconditional outcome mixture to Theorem 1(b) and Corollary 1(b). -/
noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- The second term may have arbitrary conditional distributions when Ω vanishes. -/
private theorem mixture_estimate {Ω r s e : ℝ} (ho : 0 ≤ Ω)
    (hr : 0 ≤ r) (he : r ≤ e) (hs : s ≤ 1) :
    1 / (1+Ω) * r + Ω / (1+Ω) * s ≤ e + Ω := by
  have hd : 0 < 1 + Ω := by positivity
  have h1 : 1 / (1+Ω) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have h2 : Ω / (1+Ω) ≤ Ω := (div_le_iff₀ hd).mpr (by nlinarith)
  calc
    _ ≤ 1 / (1+Ω) * r + Ω / (1+Ω) :=
      add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hs)
    _ ≤ _ := add_le_add ((mul_le_of_le_one_left hr h1).trans he) h2

theorem outcomeBoundStatement_proved : OutcomeBoundStatement (A := A) := by
  intro hI hA g hg b H J inst v σ τ hσ hτ
  let s : Word (SigB A J) 0 := Fin.elim0
  have hx : closeB b (play v σ) (play v τ) s s := by
    intro c
    have hc := cumulativeStatement_proved A H J b
    unfold s
    rw [(hc (play v σ)).1, (hc (play v τ)).1]
    simp
  have h := comparisonStatement_proved hI hA g hg b H J v σ τ hσ hτ 0 (Nat.zero_le H) s s hx
  have hm := outcomeStatement_proved g H J b hI (NeZero.pos J) v
  let q := (gameB v).outcome σ
  obtain ⟨hu,hs⟩ := hm σ q
  obtain ⟨hw,ht⟩ := hm τ q
  have ho := bigOmega_nonneg A H J b
  exact (tv_two_terms _ _ _ _ _ _ (by positivity) (by positivity) hs ht).trans
    (mixture_estimate ho (tv_nonneg _ _) h (tv_le_one hu hw))

/-- thm:main_b -/
theorem mainTheoremStatement_proved : KM.V3.MainTheoremStatement (A := A) :=
  main_of_bounds constructionStatement_proved finiteStatement_proved (omegaStatement_proved A)
    elaborationStatement_proved outcomeBoundStatement_proved

/-- cor:main_b, for elaborations with countable type spaces. -/
theorem robustDistributionUniqueStatement_proved : KM.V3.RobustDistributionUniqueStatement (A := A) :=
  robust_of_main mainTheoremStatement_proved

/-- cor:main_b, for elaborations with finite type spaces. -/
theorem finiteRobustDistributionUniqueStatement_proved :
    KM.V3.FiniteRobustDistributionUniqueStatement (A := A) :=
  finite_of_main mainTheoremStatement_proved

end KM.PartB
