import KM.Nested.Normality
import KM.Nested.Comparison
import KM.Nested.Incentives

/-! First compare the original draw, then allow for the entire added part.
The same real number bounds the distances of every pair of equilibria. -/
noncomputable section
open Classical
namespace KM.Nested

private theorem average_tv {D B : Type} [Fintype D] [Nonempty D] [Fintype B]
    (p q : D → B → ℝ) (r : ℝ) (h : ∀ d, tv (p d) (q d) ≤ r) :
    tv (fun a => avg fun d => p d a) (fun a => avg fun d => q d a) ≤ r := by
  let w : D → ℝ := fun _ => (Fintype.card D : ℝ)⁻¹
  have hw : IsProbability w := by
    refine ⟨fun _ => by unfold w; positivity, ?_⟩
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have he (f : D → B → ℝ) : (fun a => avg fun d => f d a) = actionMeasure w f := by
    funext a
    rw [avg, div_eq_inv_mul, Finset.mul_sum]
    rfl
  rw [he, he]
  exact tv_actionMeasure_le_uniform hw p q h

variable {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]

theorem listTVStatement_proved : ListTVStatement A := by
  intro hI g hg N J hN hJ b σ τ hσ hτ
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero J := ⟨hJ.ne'⟩
  have he (π : Policy A N J) : nu π = fun a =>
      avg (fun k : Fin N => avg fun s : Fin k.val → Card A J => P π k.val (pad N s) a) :=
    funext (nu_prefix π)
  rw [he σ, he τ]
  refine average_tv (fun (k : Fin N) a => avg fun s : Fin k.val → Card A J =>
    P σ k.val (pad N s) a) (fun (k : Fin N) a => avg fun s : Fin k.val → Card A J =>
    P τ k.val (pad N s) a) _ ?_
  intro k
  refine average_tv (fun s : Fin k.val → Card A J => P σ k.val (pad N s))
    (fun s : Fin k.val → Card A J => P τ k.val (pad N s)) _ ?_
  intro s
  obtain ⟨hprod, hgap⟩ := productGapStatement_proved A σ τ k.val (pad N s) (pad N s)
  refine hprod.trans (hgap.trans ?_)
  rw [listBound, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (forwardStatement_proved A g hg b σ τ hσ hτ k.val k.isLt (pad N s)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
    (err_nonneg A J N)

theorem outcomeTVStatement_proved : OutcomeTVStatement A := by
  intro hI g hg N J hN hJ b E σ τ hσ hτ
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero J := ⟨hJ.ne'⟩
  have hν := listTVStatement_proved A hI g hg N J hN hJ b (E.lists σ) (E.lists τ)
    (incentives E σ hσ) (incentives E τ hτ)
  obtain ⟨f,hf,hs,he⟩ := outcomeSplitStatement_proved A N J hN hJ g b E σ
  obtain ⟨f',hf',hs',he'⟩ := outcomeSplitStatement_proved A N J hN hJ g b E τ
  rw [he, he']
  exact (mixture_distance hf hf' hs hs' (R_nonneg A b N J)).trans
    (div_le_div_of_nonneg_right (add_le_add hν le_rfl) (normalizer_pos A b N J).le)

theorem diameterStatement_proved : DiameterStatement A := by
  intro hI g hg N J hN hJ b ρ hb hρ hr hl E hex
  constructor
  · apply csSup_le (E.game.outcomeDistances_nonempty hex)
    rintro _ ⟨σ, τ, hσ, hτ, rfl⟩
    exact outcomeTVStatement_proved A hI g hg N J hN hJ b E σ τ hσ hτ
  · rw [bound, div_lt_iff₀ (normalizer_pos A b N J)]
    have hrisk : 0 ≤ risk A b := by unfold risk; positivity
    linarith [(massBoundStatement_proved A N J hJ b hb).2,
      mul_nonneg hρ.le (R_nonneg A b N J)]

end KM.Nested
