import KM.V3.PriorTargets

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem fullMass_pos : 0 < D.fullMass := by
  have hJ : (0 : ℝ) < D.J := Nat.cast_pos.mpr D.J_pos
  unfold fullMass
  positivity

theorem fullCard : Fintype.card D.Full = D.J ^ (Fintype.card (Coord A) * D.N) := by
  simp [Full, Comparison.History, Comparison.Noise, pow_mul]

theorem total_reference : (∑ _x : D.Full, D.fullMass) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D.fullCard, Nat.cast_pow, fullMass]
  field_simp [D.J_pos.ne']

theorem small_add_large : D.ProbSmall + D.ProbLarge = 1 := by
  unfold ProbSmall ProbLarge
  rw [Fintype.sum_subtype_add_sum_subtype _ (fun _ : D.Full => D.fullMass)]
  exact D.total_reference

theorem probLarge_eq : D.ProbLarge = largeProbability (A := A) D.b D.nu D.N D.J := by
  unfold largeProbability ProbLarge
  rw [Finset.sum_div]
  simp_rw [ite_div, zero_div, D.fullCard, Nat.cast_pow]
  change (∑ _x : D.Large, D.fullMass) = ∑ x : D.Full, if small D.b D.nu x then 0 else D.fullMass
  have hs := Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := fun x : D.Full => ¬ small D.b D.nu x) (fun _ => D.fullMass)
  have he : (∑ _x : D.Large, D.fullMass) =
      ∑ _x ∈ Finset.univ.filter (fun x : D.Full => ¬ small D.b D.nu x), D.fullMass := by
    simpa only [Finset.subtype_univ] using hs
  rw [he]
  simp only [Finset.sum_filter]
  congr 1
  funext x
  split_ifs <;> rfl

theorem small_nonempty (h : D.ProbLarge ≤ D.b ^ 2) : Nonempty D.Small := by
  by_contra! he
  have hn : D.ProbSmall = 0 := by simp [ProbSmall]
  have hp := D.small_add_large
  rw [hn, zero_add] at hp
  nlinarith [D.b_pos, D.b_lt_half, mul_lt_mul_of_pos_left D.b_lt_half D.b_pos]

end KM.V3.Prior.Data
