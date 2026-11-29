import KM.V3.ProofTargets
import KM.V3.PriorNumerator
import KM.V3.ComparisonComponent
import KM.V3.Averaging

noncomputable section
open scoped BigOperators
open Classical
namespace KM.V3.Prior.Data
open Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem bneResponse_of_originalPayoffs (hmass : 0 < D.totalMass)
    (hB : ResponseStatement D.b D.v) (hG : D.OriginalPayoffsStatement) :
    D.BNEResponseStatement := by
  intro hinj hr hv σ hσ
  let R (i : I) := respLip D.b i (D.v i) * (D.regularError + D.b * ‖D.v i‖ / (2 * D.J))
  let Rmax := sSup (Set.range R)
  have hR (i : I) : R i ≤ Rmax := le_csSup (Set.finite_range R).bddAbove ⟨i,rfl⟩
  have hc (k : Fin D.N) (ξ : Comparison.History (Coord A) D.J k.val) (i : I) (l : Cut A i) :
      |D.rule σ k ξ ⟨i,l⟩ - response D.b i (D.v i)
        (fun a => Comparison.conditionalValue D.nu (V D.g D.b) (D.rules hr σ) k.isLt.le ξ ⟨i,a⟩) l| ≤ R i := by
    let o (r : Fin D.J) : D.Original := ⟨k,ξ,r⟩
    let y := fun a => Comparison.conditionalValue D.nu (V D.g D.b) (D.rules hr σ) k.isLt.le ξ ⟨i,a⟩
    choose e he₁ he₂ using fun r => hG hr hv σ hσ i (o r)
    let μ := fun r => σ i (D.orig i (o r))
    have hreg : 0 ≤ D.regularError := (norm_nonneg _).trans (he₁ ⟨0,D.J_pos⟩)
    apply (hB D.b_pos D.hA hinj).2 i D.J D.J_pos y D.regularError hreg μ e he₁ _ l
    intro r a ha c
    let t := D.orig i (o r)
    have hpay := hσ i t a ha c
    rw [D.numeratorBridgeStatement_proved hv σ i t c,
      D.numeratorBridgeStatement_proved hv σ i t a] at hpay
    have hmar : 0 < D.unnormalizedMarginal i t := by
      have H := (D.elaboration hv).positive_marginal i t
      change 0 < (D.elaboration hv).marginal i t at H
      rw [D.marginal_eq_of_valid] at H
      exact (div_pos_iff_of_pos_right hmass).mp H
    have hn := (div_le_div_iff_of_pos_right hmar).mp hpay
    rw [show t = D.orig i (o r) from rfl, he₂ r c, he₂ r a] at hn
    exact (mul_le_mul_iff_right₀ (D.refMarginal_pos _)).mp hn
  have hnon (i : I) : 0 ≤ R i := by
    let k : Fin D.N := ⟨0,D.N_pos⟩
    let l : Cut A i := ⟨0, by have := D.hA i; omega⟩
    let ξ : Comparison.History (Coord A) D.J k.val := Fin.elim0
    exact (abs_nonneg _).trans (hc k ξ i l)
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.mp (by have := D.hI; omega)
  have hm : 0 ≤ Rmax := (hnon i₀).trans (hR i₀)
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hm, ?_⟩
  intro k ξ
  rw [responseError, mul_comm]
  apply Comparison.norm_le_of_coordinates _ hm
  rintro ⟨i,l⟩
  exact (hc k ξ i l).trans (hR i)

end KM.V3.Prior.Data
