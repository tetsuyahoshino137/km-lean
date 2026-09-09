import KM.QuantileExtensionNumerators
import KM.NormalExtensionNumerators
import KM.FiniteIndicatorSums
import KM.FiniteLabelScores

noncomputable section
namespace KM.QuantileExtension
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
local instance quantileEquilibriumIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileEquilibriumPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (R C : I) (recipient : E.Types R) {Θ K : ℕ} (source : Fin K → E.Types C)
  (S : (i : I) → Set (E.Types i)) (g : BaseGame I A)
  (Rhigh Rlow : A R) (Chigh : A C) (fillerAction : ∀ i, A i)
  (profiles : Fin (K+1) → (h : Opponent R) → A h.val) (r v : ℝ)
  (hr : 0 < r) (hv : 0 < v) (hΘ : 0 < Θ)


/-- Every comparison flag obeys the binary threshold correspondence, including ties. -/
theorem flag_binary (hRC : R ≠ C) (hR : Rhigh ≠ Rlow)
    (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy) (hσ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).IsBNE σ)
    (m : Fin Θ) (l : Fin K) :
    BinaryBestResponse (σ R (flagType E R C recipient source m l) Rhigh)
      (σ C (.inl (source l)) Chigh-OutputLabels.midpoint Θ m.val) := by
  have hZ := normalizer_pos R r v hr hv hΘ (K := K)
  have hb := (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).bne_binary_best_response_of_numerator hσ R
    (flagType E R C recipient source m l) Rhigh Rlow hR (by
      intro a hah hal
      rw [flag_numerator E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC σ m l a, flag_numerator E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC σ m l Rlow]
      simp only [if_neg hah, if_neg hal, if_neg (Ne.symm hR), ↓reduceIte]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hr) hZ)
  rw [flag_numerator E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC σ m l Rhigh, flag_numerator E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC σ m l Rlow] at hb
  simp only [if_neg (Ne.symm hR), ↓reduceIte, sub_zero] at hb
  apply (binaryBestResponse_iff_positive_scale (one_div_pos.mpr hZ)).mp
  convert hb using 1 <;> ring

/-- Every final type maximizes the common flags' exact finite telescoping score. -/
theorem final_best_response (hRC : R ≠ C)
    (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy) (hσ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).IsBNE σ)
    (m : Fin Θ) (h : Opponent R) (a : A h.val)
    (ha : 0 < σ h.val (finalType E R C recipient source m h) a) (b : A h.val) :
    OutputLabels.finiteLabelScore (fun l => profiles l h)
      (fun l => σ R (flagType E R C recipient source m l) Rhigh) b ≤
    OutputLabels.finiteLabelScore (fun l => profiles l h)
      (fun l => σ R (flagType E R C recipient source m l) Rhigh) a := by
  have hb := ((game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).interimPayoff_le_iff_numerator_le σ h.val
    (finalType E R C recipient source m h) b a).mp
      (hσ h.val (finalType E R C recipient source m h) a ha b)
  rw [final_numerator E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC σ m h b, final_numerator E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ hRC σ m h a] at hb
  exact (div_le_div_iff_of_pos_right (normalizer_pos R r v hr hv hΘ)).mp hb

#print axioms flag_binary
#print axioms final_best_response
end KM.QuantileExtension
