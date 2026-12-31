import KM.PartA.GridTargets

noncomputable section
open Classical
namespace KM.PartA

variable {I : Type}

theorem gridStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (W : ℝ) (J : ℕ) :
    GridStatement A W J := by
  intro hW hJ
  have hcard : Fintype.card (Σ i, A i) = dimA A := Fintype.card_sigma
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h : 0 < mesh W J := div_pos hW hJ'
  have hWJ : (J : ℝ) * mesh W J = W := by
    unfold mesh
    field_simp
  have href (r : Fin J) : grid W r.rev = -grid W r := by
    have hr : (r.rev.val : ℝ) + 1 + r.val = J := by
      exact_mod_cast (show r.rev.val + 1 + r.val = J by rw [Fin.val_rev]; omega)
    unfold grid
    nlinarith [congrArg (fun a : ℝ => a * mesh W J) hr]
  refine ⟨hcard, ?_, h, ?_, href, ?_⟩
  · simp only [Sig, Fintype.card_fun, Fintype.card_fin, hcard]
  · intro r
    have hr : (r.val : ℝ) + 1 ≤ J := by exact_mod_cast r.isLt
    have h0 : (0 : ℝ) ≤ r.val := by positivity
    unfold grid
    apply abs_le.mpr
    constructor <;> nlinarith
  · have hs := Equiv.sum_comp (Fin.revPerm (n := J)) (fun r => grid W r)
    change (∑ r : Fin J, grid W r.rev) = _ at hs
    simp only [href, Finset.sum_neg_distrib] at hs
    have hz : (∑ r : Fin J, grid W r) = 0 := by linarith
    simp [avg, hz]

end KM.PartA
