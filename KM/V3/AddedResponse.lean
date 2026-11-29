import KM.V3.ComparisonScores
import KM.V3.PriorNumerator
import KM.V3.PriorValidity

noncomputable section
open scoped BigOperators
open Classical
namespace KM.V3.Prior.Data
open Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem pure_of_num_unique (h : D.Valid) (σ : D.Strategy) (hσ : (D.elaboration h).IsBNE σ)
    (i : I) (t : D.Ty i) (a : A i) (ha : ∀ c, c ≠ a → D.numerator D.pi σ i t c < D.numerator D.pi σ i t a) :
    σ i t a = 1 := by
  have hT : 0 < D.totalMass :=
    lt_of_le_of_ne (Finset.sum_nonneg fun t _ => D.pi_nonneg t) (D.totalMass_ne_zero_of_valid h).symm
  have hm : 0 < D.unnormalizedMarginal i t := by
    have hp : 0 < (D.elaboration h).marginal i t := (D.elaboration h).positive_marginal i t
    rw [D.marginal_eq_of_valid h] at hp
    exact (div_pos_iff_of_pos_right hT).mp hp
  apply mass_one_of_unique_max _ (D.numerator D.pi σ i t) a ha
  intro c hc d
  have hp := hσ i t c hc d
  simp only [D.numeratorBridgeStatement_proved h σ] at hp
  exact (div_le_div_iff_of_pos_right hm).mp hp

theorem compare_of_bne (h : D.Valid) (σ : D.Strategy) (hσ : (D.elaboration h).IsBNE σ)
    (x : D.Large) (i j : I) (hj : j ≠ i) (r : Fin D.J) (l : Cut A j) :
    let θ := theta D.b (D.X σ x.val) j l
    (signal r < θ → σ i (D.compare i x j hj r l) (D.designatedOne i) = 1) ∧
    (θ < signal r → σ i (D.compare i x j hj r l) (D.designatedZero i) = 1) := by
  let θ := theta D.b (D.X σ x.val) j l
  have hν : 0 < D.kappa * ((D.N : ℝ) * D.J) := mul_pos (D.kappa_pos x)
    (mul_pos (Nat.cast_pos.mpr D.N_pos) (Nat.cast_pos.mpr D.J_pos))
  have hden : 0 < 2 - D.b + |D.chi x.val j r l| := by linarith [D.b_lt_half, abs_nonneg (D.chi x.val j r l)]
  have hd := D.designated_distinct i
  constructor
  · intro hr
    apply D.pure_of_num_unique h σ hσ
    intro c hc
    rw [D.compare_numerator, D.compare_numerator, if_neg hc, if_pos rfl]
    apply mul_lt_mul_of_pos_left _ hν
    split_ifs
    · exact div_pos (sub_pos.mpr hr) hden
    · exact lt_trans (by norm_num : (-1 : ℝ) < 0) (div_pos (sub_pos.mpr hr) hden)
  · intro hr
    apply D.pure_of_num_unique h σ hσ
    intro c hc
    rw [D.compare_numerator, D.compare_numerator, if_neg hd,if_pos rfl]
    apply mul_lt_mul_of_pos_left _ hν
    by_cases h1 : c = D.designatedOne i
    · rw [if_pos h1]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hr) hden
    · rw [if_neg h1,if_neg hc]; norm_num

end KM.V3.Prior.Data
