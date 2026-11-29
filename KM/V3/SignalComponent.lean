import KM.V3.PriorTargets

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

def signalProfile (i : I) (o : D.Original) (c : Opp A i) : D.Profile :=
  fun j => if h : j = i then D.orig j o else D.commit j (c ⟨j,h⟩)

theorem signalSupport_iff (t : D.Profile) (i : I) (o : D.Original) (c : Opp A i) :
    D.signalSupport t i o c ↔ t = D.signalProfile i o c := by
  constructor
  · rintro ⟨hi, hj⟩
    funext j
    by_cases h : j = i
    · subst j; simpa only [signalProfile, dif_pos rfl] using hi
    · simpa only [signalProfile, dif_neg h] using hj ⟨j,h⟩
  · rintro rfl
    refine ⟨by simp [signalProfile], fun j => ?_⟩
    simp [signalProfile, j.property]

private theorem index_unique {t : D.Profile} {i i' : I} {o o' : D.Original}
    {c : Opp A i} {c' : Opp A i'}
    (h : D.signalSupport t i o c) (h' : D.signalSupport t i' o' c') : i' = i := by
  by_contra hn
  have hh := (h.2 ⟨i',hn⟩).symm.trans h'.1
  cases hh

private theorem coords_unique {t : D.Profile} {i : I} {o o' : D.Original}
    {c c' : Opp A i} (h : D.signalSupport t i o c) (h' : D.signalSupport t i o' c') :
    o' = o ∧ c' = c := by
  constructor
  · exact Sum.inl.inj (h'.1.symm.trans h.1)
  · funext j
    exact Sum.inl.inj (Sum.inr.inj ((h'.2 j).symm.trans (h.2 j)))

theorem signalFormulaStatement_proved : D.SignalFormulaStatement := by
  constructor
  · intro t i o c ht
    unfold pi4
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single o]
      · rw [Finset.sum_eq_single c, if_pos ht]
        · intro c' _ hne
          exact if_neg fun hc => hne (D.coords_unique ht hc).2
        · simp
      · intro o' _ hne
        exact Finset.sum_eq_zero fun c' _ => if_neg fun hc => hne (D.coords_unique ht hc).1
      · simp
    · intro i' _ hne
      exact Finset.sum_eq_zero fun o' _ => Finset.sum_eq_zero fun c' _ =>
        if_neg fun hc => hne (D.index_unique ht hc)
    · simp
  · intro t ht
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun o _ =>
      Finset.sum_eq_zero fun c _ => if_neg fun h => ht ⟨i, o, c, h⟩

theorem sum_signalProfile (i : I) (o : D.Original) (c : Opp A i) (w : ℝ) :
    (∑ t : D.Profile, if D.signalSupport t i o c then w else 0) = w := by
  simp_rw [D.signalSupport_iff]
  letI : Nonempty D.Profile := ⟨D.signalProfile i o c⟩
  simp

theorem sum_pi4_reference :
    (∑ t, D.pi4 t) = ∑ _i : I, ∑ o : D.Original, D.b * signal o.2.2 * D.refMarginal o := by
  unfold pi4
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_comm]
  simp_rw [D.sum_signalProfile]
  rw [← Finset.mul_sum, (D.q0 i).finite_total, mul_one]

private theorem sum_fin_val (n : ℕ) : (∑ s : Fin n, (s.val : ℝ)) = (n : ℝ) * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

theorem sum_signals (J : ℕ) (hJ : 0 < J) : (∑ s : Fin J, signal s) = (J : ℝ) / 2 := by
  unfold signal
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_fin_val]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hJ.ne']
  ring

theorem signal_first_moment :
    (∑ o : D.Original, signal o.2.2 * D.refMarginal o) = 1 / 2 := by
  rw [Fintype.sum_sigma]
  have slice (k : Fin D.N) :
      (∑ u : Comparison.History (Coord A) D.J k.val × Fin D.J,
        signal u.2 * D.refMarginal ⟨k, u⟩) = 1 / (2 * (D.N : ℝ)) := by
    rw [Fintype.sum_prod_type]
    simp only [refMarginal, ← Finset.sum_mul, sum_signals _ D.J_pos, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hc : Fintype.card (Comparison.History (Coord A) D.J k.val) =
        D.J ^ (Fintype.card (Coord A) * k.val) := by
      simp [Comparison.History, Comparison.Noise, pow_mul]
    rw [hc, Nat.cast_pow]
    field_simp [Nat.cast_ne_zero.mpr D.J_pos.ne', Nat.cast_ne_zero.mpr D.N_pos.ne']
  simp_rw [slice]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr D.N_pos.ne']

theorem total_pi4 : (∑ t, D.pi4 t) = (Fintype.card I : ℝ) * D.b / 2 := by
  rw [D.sum_pi4_reference]
  simp_rw [mul_assoc, ← Finset.mul_sum, D.signal_first_moment]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end KM.V3.Prior.Data
