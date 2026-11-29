import KM.V3.Comparison
import KM.V3.Threshold
import KM.V3.RuleIdentities
import KM.V3.Diameter

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem nu_pos : 0 < D.nu := by
  obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (by have := D.hI; omega)
  have hi : 0 < Fintype.card (A i) := by have := D.hA i; omega
  have hm : 0 < mStar (A := A) := hi.trans_le (Finset.le_sup (f := fun j => Fintype.card (A j)) (Finset.mem_univ i))
  have hd := D.coord_card_pos
  unfold nu Geometry.nu
  have hb := D.b_pos
  positivity

private theorem zClose_error_small (e : ℝ) (he : 0 < e) :
    ∃ J₀ : ℕ, ∀ (J : ℕ) (hJ : 0 < J), J₀ ≤ J →
      ({D with J := J, J_pos := hJ} : Data I A).responseError ≤ e := by
  let d := Real.sqrt (Fintype.card (Coord A))
  have hd : 0 < d := Real.sqrt_pos.2 (by exact_mod_cast D.coord_card_pos)
  let K i := respLip D.b i (D.v i) * (payoffBound D.g * (4 * (Fintype.card (Coord A) : ℝ) + D.b) +
    D.b * ‖D.v i‖ / 2)
  obtain ⟨J₀,h₀⟩ := exists_nat_gt (sSup (Set.range K) * d / e)
  refine ⟨J₀, ?_⟩
  intro J hJ hbound
  let E : Data I A := {D with J := J, J_pos := hJ}
  let R i := respLip E.b i (E.v i) * (E.regularError + E.b * ‖E.v i‖ / (2*J))
  have hR (i : I) : R i = K i / J := by
    dsimp only [R,K,E,v,regularError]
    ring
  have hJr : (0:ℝ) < J := by exact_mod_cast hJ
  have hh : sSup (Set.range K) * d < J * e :=
    (div_lt_iff₀ he).mp (h₀.trans_le (by exact_mod_cast hbound))
  have hmax : sSup (Set.range R) ≤ e / d := by
    obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.mp (by have := D.hI; omega)
    apply csSup_le (s := Set.range R) (show (Set.range R).Nonempty from ⟨R i₀, i₀, rfl⟩)
    rintro _ ⟨i,rfl⟩
    rw [hR, div_le_div_iff₀ hJr hd]
    exact (mul_le_mul_of_nonneg_right (le_csSup (Set.finite_range K).bddAbove ⟨i,rfl⟩) hd.le).trans
      (by linarith)
  change d * sSup (Set.range R) ≤ e
  exact (le_div_iff₀' hd).mp hmax

/-- Appendix A.4 fixes N, applies Lemma A at τ and only then makes the grid
fine enough for the BNE error from Lemma H. -/
theorem zClose_of_bneResponse
    (hB : ResponseStatement D.b D.v)
    (hH : ∀ J (hJ : 0 < J), ({D with J := J, J_pos := hJ} : Data I A).BNEResponseStatement) :
    D.ZCloseStatement := by
  intro hinj hN τ hτ
  have hresp := (hB D.b_pos D.hA hinj).1
  have hV := (thresholdStatement_proved D.g D.b D.hA D.b_pos D.b_lt_half).2.2.2
  have hL : 0 ≤ fLip D.b D.v := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    apply Real.sSup_nonneg
    rintro _ ⟨i,rfl⟩
    have hgap : 0 ≤ minGap (D.v i) := Real.sInf_nonneg (by rintro _ ⟨a,b,h,rfl⟩; exact abs_nonneg _)
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) (mul_nonneg D.b_pos.le hgap))
  have hvalue : 0 < Fintype.card (PayCoord A) := by
    obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (by have := D.hI; omega)
    obtain ⟨a⟩ : Nonempty (A i) := Fintype.card_pos_iff.mp (by have := D.hA i; omega)
    exact Fintype.card_pos_iff.mpr ⟨⟨i,a⟩⟩
  let s : Comparison.Data (Coord A) (PayCoord A) :=
    { stateDim_pos := D.coord_card_pos, valueDim_pos := hvalue, P := Geometry.P, bounded_P := hresp.2.1,
      f := fun y => ⟨f D.b D.v y, hresp.2.2.1 y⟩, Lf := fLip D.b D.v, Lf_nonneg := hL,
      lipschitz_f := hresp.2.2.2, V := V D.g D.b, continuous_V := hV.1,
      M := vBound D.g D.b, bound_V := hV.2.1, ν := D.nu, ν_pos := D.nu_pos, N := D.N, N_pos := D.N_pos }
  obtain ⟨e,he,J₁,Hc⟩ := Comparison.comparisonStatement_proved s hN.2 τ hτ
  obtain ⟨J₂,He⟩ := D.zClose_error_small e he
  refine ⟨max J₁ J₂, ?_⟩
  intro J hJ hj
  intro E hv σ σ' hσ hσ'
  let hr := E.ruleRangeStatement_proved
  have heJ := He J hJ ((le_max_right ..).trans hj)
  have hrule (σ : E.Strategy) (hb : (E.elaboration hv).IsBNE σ) :
      Comparison.responseCondition s.ν s.V s.f (E.rules hr σ) e :=
    Comparison.response_mono (hH J hJ hinj hr hv σ hb) heJ
  intro x
  have hclose := Hc J ((le_max_left ..).trans hj) hJ (E.rules hr σ) (E.rules hr σ')
    (hrule σ hσ) (hrule σ' hσ') x
  have hz (σ : E.Strategy) : Comparison.averageRule (E.rules hr σ) x = E.cumulativeVector σ x :=
    PiLp.ext (fun c => E.averageRule_eq_Z hr σ x c)
  simpa only [hz] using hclose

end KM.V3.Prior.Data
