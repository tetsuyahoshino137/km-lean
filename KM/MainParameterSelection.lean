import KM.Parameters
import KM.ParabolicActualFeedback

/-! The source's exact n-player constants and selection order:
fixed cutoff and correction constants, then (ε,ρ)→(s,η)→ν→N.
The later actuator precision does not enter any input or choice here. -/
noncomputable section
namespace KM
open TimeAgentFeedback Analysis.ParabolicTransport ConditionalComparison
open scoped BigOperators NNReal ContDiff
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance mainSelectionDecidableEq : DecidableEq I := Classical.decEq I

def maxActionCard (I : Type) (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] : ℕ :=
  Finset.univ.sup (fun i => Fintype.card (A i))

theorem actionCard_le_max (i : I) : Fintype.card (A i) ≤ maxActionCard I A :=
  Finset.le_sup (f := fun i => Fintype.card (A i)) (Finset.mem_univ i)

theorem maxActionCard_ge_two [Nonempty I] (hA : ∀ i, 2 ≤ Fintype.card (A i)) :
    2 ≤ maxActionCard I A := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (hA i).trans (actionCard_le_max i)

/-- The smooth cutoff hypotheses are exactly the conclusions already
constructed from the base game. The PDE and comparison estimates are
proved inside this theorem, not supplied as assumptions. -/
theorem choose_main_parameters [∀ i, Nonempty (A i)]
    (V : StateSpace I A → StateSpace I A) (hV : ContDiff ℝ ∞ V)
    (hsupport : HasCompactSupport V) (L : NNReal)
    {κ₀ C ε ρ : ℝ} (hκ₀ : 0 < κ₀) (hC : 0 ≤ C) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ s η : ℝ, 0 < s ∧ 0 < η ∧ s+2*η < κ₀ ∧
      ∃ ν : NNReal, 0 < ν ∧
      ∃ N : ℕ, ∃ hN : 0 < N, ∃ center : ActionProfile I A → ℝ,
        realizationD (Fintype.card I) C*(s+2*η) < min (ε/4) (ρ/16) ∧
        realizationK (Fintype.card I) (maxActionCard I A) *
          badTypeBound (Fintype.card I) (L : ℝ) (ν : ℝ)
            (Fintype.card (Coordinate I A)) s < min (ε/4) (ρ/16) ∧
        IsProbability center ∧
        Nonempty (FeedbackCandidates N V (ν : ℝ) η) ∧
        (∀ x : Strategy I A N, IsFeedbackEquilibrium V (ν : ℝ) η x →
          tv (outcomeLaw hN x) center < ρ/8) := by
  obtain ⟨s,η,hs,hη,hsmall,hD⟩ := exists_regularization_parameters
    hκ₀ (realizationD_nonneg hC) hε hρ
  obtain ⟨ν,hν,hnoise⟩ := exists_noise_parameter
    (K := realizationK (Fintype.card I) (maxActionCard I A))
    (n := (Fintype.card I : ℝ)) (L := (L : ℝ))
    (d := (Fintype.card (Coordinate I A) : ℝ)) hs hε hρ
  let νn : NNReal := ⟨ν,hν.le⟩
  have hνn : 0 < νn := hν
  obtain ⟨v,Cp,hCp,hterminal,hradius,hdiam,hNchoice⟩ :=
    smooth_payoff_feedback_concentration V hV hsupport νn hνn η hη
  obtain ⟨N,hNmin,hN,hstep,hcenter,hFE,hR,hall,hdiamN⟩ := hNchoice ρ hρ 1
  refine ⟨s,η,hs,hη,hsmall,νn,hνn,N,hN,canonicalLaw N (νn : ℝ) η v,hD,?_,hcenter,hFE,hall⟩
  exact hnoise

#print axioms choose_main_parameters
end KM
