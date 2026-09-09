import KM.Regularization

/-! Nash's continuous improvement map, used to prove existence rather than
assuming nonempty equilibrium sets. The evaluation vector is fixed during
each action comparison; this algebra also applies to feedback games. -/
noncomputable section
namespace KM.NashMap
open scoped BigOperators
open KM.Regularization
variable {A : Type*} [Fintype A]

def gain (x w : A → ℝ) (a : A) : ℝ := max 0 (w a-dot x w)
def totalGain (x w : A → ℝ) : ℝ := ∑ a, gain x w a
def improve (x w : A → ℝ) (a : A) : ℝ := (x a+gain x w a)/(1+totalGain x w)

theorem totalGain_nonneg (x w : A → ℝ) : 0 ≤ totalGain x w :=
  Finset.sum_nonneg (fun a _ => le_max_left _ _)

theorem improve_simplex {x w : A → ℝ} (hx : Simplex x) : Simplex (improve x w) := by
  have hd : 0 < 1+totalGain x w := by linarith [totalGain_nonneg x w]
  constructor
  · intro a
    exact div_nonneg (add_nonneg (hx.1 a) (le_max_left _ _)) hd.le
  · unfold improve
    rw [← Finset.sum_div, Finset.sum_add_distrib, hx.2]
    exact div_self (ne_of_gt hd)

theorem support_value_le_average {x w : A → ℝ} (hx : Simplex x) :
    ∃ a, 0 < x a ∧ w a ≤ dot x w := by
  classical
  by_contra! h
  have hsumpos : 0 < ∑ a, x a := by rw [hx.2]; norm_num
  obtain ⟨a, ha, hxpos⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun a (_ : a ∈ (Finset.univ : Finset A)) => hx.1 a)).mp hsumpos
  have hpositive : 0 < ∑ a, x a*(w a-dot x w) := by
    apply Finset.sum_pos'
    · intro b _
      by_cases hb : x b = 0
      · simp [hb]
      · exact (mul_pos (lt_of_le_of_ne (hx.1 b) (Ne.symm hb))
          (sub_pos.mpr (h b (lt_of_le_of_ne (hx.1 b) (Ne.symm hb))))).le
    · exact ⟨a, ha, mul_pos hxpos (sub_pos.mpr (h a hxpos))⟩
  have hzero : (∑ a, x a*(w a-dot x w)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hx.2, one_mul]
    exact sub_self _
  linarith

theorem fixed_improve_support [Nonempty A] {x w : A → ℝ}
    (hx : Simplex x) (hfix : improve x w = x) : supportMax x w := by
  have hd : 0 < 1+totalGain x w := by linarith [totalGain_nonneg x w]
  have hgain (a : A) : gain x w a = x a*totalGain x w := by
    have h := congrFun hfix a
    change (x a+gain x w a)/(1+totalGain x w) = x a at h
    have hm := (div_eq_iff (ne_of_gt hd)).mp h
    linarith
  obtain ⟨a, hxa, hwa⟩ := support_value_le_average hx
  have hga : gain x w a = 0 := max_eq_left (sub_nonpos.mpr hwa)
  have hG : totalGain x w = 0 := by nlinarith [hgain a]
  have hw (b : A) : w b ≤ dot x w := by
    have hg : gain x w b = 0 := by rw [hgain b, hG, mul_zero]
    have hle : w b-dot x w ≤ gain x w b := le_max_right _ _
    linarith
  apply (supportMax_iff_VI hx).mpr
  intro y hy
  have havg : dot y w ≤ dot x w := by
    calc
      dot y w ≤ ∑ b, y b*dot x w := Finset.sum_le_sum
        (fun b _ => mul_le_mul_of_nonneg_left (hw b) (hy.1 b))
      _ = dot x w := by rw [← Finset.sum_mul, hy.2, one_mul]
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact sub_nonpos.mpr havg

theorem improve_continuous {X : Type*} [TopologicalSpace X]
    (x w : X → A → ℝ) (hx : Continuous x) (hw : Continuous w) :
    Continuous (fun z => improve (x z) (w z)) := by
  have hg : Continuous (fun z => totalGain (x z) (w z)) := by
    unfold totalGain gain dot
    fun_prop
  apply continuous_pi
  intro a
  apply Continuous.div
  · unfold gain dot
    fun_prop
  · exact continuous_const.add hg
  · intro z
    have := totalGain_nonneg (x z) (w z)
    linarith

#print axioms fixed_improve_support
end KM.NashMap
