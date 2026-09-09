import Mathlib

/-! TeX `eq:variational`, lines 483–523. The evaluation vector Y is fixed
in every comparison. No derivative of the dependence of Y on a strategy is taken. -/
namespace KM.Regularization
open scoped BigOperators
variable {A : Type*} [Fintype A]

def Simplex (x : A → ℝ) : Prop := (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1
def dot (x w : A → ℝ) : ℝ := ∑ a, x a * w a
def supportMax (x w : A → ℝ) : Prop := ∀ a, 0 < x a → ∀ b, w b ≤ w a
def VI (x w : A → ℝ) : Prop :=
  ∀ y, Simplex y → ∑ a, (y a - x a) * w a ≤ 0
def objective (η : ℝ) (Y x : A → ℝ) : ℝ :=
  ∑ a, (x a * Y a - η * (x a) ^ 2)
def sqDistance (y x : A → ℝ) : ℝ := ∑ a, (y a - x a) ^ 2

theorem sqDistance_nonneg (y x : A → ℝ) : 0 ≤ sqDistance y x :=
  Finset.sum_nonneg (fun a _ => sq_nonneg _)

theorem simplex_mix {x y : A → ℝ} (hx : Simplex x) (hy : Simplex y)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Simplex (fun a => (1-t) * x a + t * y a) := by
  constructor
  · intro a
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hx.1 a))
      (mul_nonneg ht0 (hy.1 a))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2]
    ring

theorem supportMax_iff_VI [Nonempty A] {x w : A → ℝ} (hx : Simplex x) :
    supportMax x w ↔ VI x w := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hmax : ∀ a, w a ≤ w b := fun a => hb a (Finset.mem_univ a)
  have havg : dot x w ≤ w b := by
    calc
      dot x w ≤ ∑ a, x a * w b := Finset.sum_le_sum (fun a _ =>
        mul_le_mul_of_nonneg_left (hmax a) (hx.1 a))
      _ = w b := by rw [← Finset.sum_mul, hx.2, one_mul]
  constructor
  · intro hs y hy
    have heq : dot x w = w b := by
      calc
        dot x w = ∑ a, x a * w b := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : x a = 0
          · simp [ha]
          · rw [le_antisymm (hmax a) (hs a (lt_of_le_of_ne (hx.1 a)
              (Ne.symm ha)) b)]
        _ = w b := by rw [← Finset.sum_mul, hx.2, one_mul]
    have hyavg : dot y w ≤ w b := by
      calc
        dot y w ≤ ∑ a, y a * w b := Finset.sum_le_sum (fun a _ =>
          mul_le_mul_of_nonneg_left (hmax a) (hy.1 a))
        _ = w b := by rw [← Finset.sum_mul, hy.2, one_mul]
    change (∑ a, (y a - x a) * w a) ≤ 0
    simp only [sub_mul, Finset.sum_sub_distrib]
    change dot y w - dot x w ≤ 0
    linarith
  · intro hvi a ha c
    have hpure : Simplex (fun a => if a = b then (1 : ℝ) else 0) := by
      constructor
      · intro a; dsimp only; split_ifs <;> norm_num
      · simp
    have hp := hvi _ hpure
    simp only [sub_mul, Finset.sum_sub_distrib] at hp
    have hrev : w b ≤ dot x w := by
      simpa [dot] using hp
    have heq : dot x w = w b := le_antisymm havg hrev
    have hz : ∑ a, x a * (w b - w a) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hx.2, one_mul]
      change w b - dot x w = 0
      rw [heq, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      mul_nonneg (hx.1 a) (sub_nonneg.mpr (hmax a)))).mp hz a (Finset.mem_univ a)
    have hba : w b = w a := by
      have := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt ha)
      exact sub_eq_zero.mp this
    exact (hmax c).trans_eq hba

theorem objective_difference (η : ℝ) (Y x y : A → ℝ) :
    objective η Y y - objective η Y x =
      (∑ a, (y a - x a) * (Y a - 2*η*x a)) - η * sqDistance y x := by
  unfold objective sqDistance
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem objective_mix_difference (η t : ℝ) (Y x y : A → ℝ) :
    objective η Y (fun a => (1-t)*x a+t*y a) - objective η Y x =
      t * (∑ a, (y a-x a)*(Y a-2*η*x a)) - η*t^2*sqDistance y x := by
  unfold objective sqDistance
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Full equivalence, including necessity, with the exact coefficient 2η. -/
theorem VI_iff_regularized_max {η : ℝ} (hη : 0 < η) {Y x : A → ℝ}
    (hx : Simplex x) :
    VI x (fun a => Y a - 2*η*x a) ↔
      ∀ y, Simplex y → objective η Y y ≤ objective η Y x := by
  constructor
  · intro h y hy
    have hv := h y hy
    have hq := sqDistance_nonneg y x
    have hid := objective_difference η Y x y
    nlinarith
  · intro h y hy
    by_contra hn
    let D := ∑ a, (y a-x a)*(Y a-2*η*x a)
    have hD : 0 < D := lt_of_not_ge hn
    let Q := sqDistance y x
    have hQ : 0 ≤ Q := sqDistance_nonneg y x
    let t := min (1/2 : ℝ) (D / (2*(η*Q+1)))
    have hden : 0 < 2*(η*Q+1) := by positivity
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hD hden)
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have htd : t * (2*(η*Q+1)) ≤ D :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    have hpos : 0 < D - η*t*Q := by nlinarith
    have hm := h _ (simplex_mix hx hy ht0.le ht1)
    have hid := objective_mix_difference η t Y x y
    change objective η Y (fun a => (1-t)*x a+t*y a) - objective η Y x =
      t*D - η*t^2*Q at hid
    have := mul_pos ht0 hpos
    nlinarith

theorem feedback_support_iff_regularized_max [Nonempty A] {η : ℝ}
    (hη : 0 < η) {Y x : A → ℝ} (hx : Simplex x) :
    supportMax x (fun a => Y a - 2*η*x a) ↔
      ∀ y, Simplex y → objective η Y y ≤ objective η Y x :=
  (supportMax_iff_VI hx).trans (VI_iff_regularized_max hη hx)

/-- Strictness of the quadratic penalty makes its maximizer unique.
This says nothing about uniqueness of feedback equilibria, since their Y
vectors need not agree. -/
theorem regularized_max_unique {η : ℝ} (hη : 0 < η) {Y x z : A → ℝ}
    (hx : Simplex x) (hz : Simplex z)
    (hmaxx : ∀ y, Simplex y → objective η Y y ≤ objective η Y x)
    (hmaxz : ∀ y, Simplex y → objective η Y y ≤ objective η Y z) : x = z := by
  have hvi := (VI_iff_regularized_max hη hx).mpr hmaxx z hz
  have hid := objective_difference η Y x z
  have hrev := hmaxz x hx
  have hq := sqDistance_nonneg z x
  have heq : sqDistance z x = 0 := by nlinarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a (_ : a ∈ (Finset.univ : Finset A)) => sq_nonneg (z a-x a))).mp heq
  funext a
  have hzero := hall a (Finset.mem_univ a)
  nlinarith [sq_nonneg (z a-x a)]

#print axioms feedback_support_iff_regularized_max
#print axioms regularized_max_unique
end KM.Regularization
