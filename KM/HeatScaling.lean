import KM.HeatThirdDerivative

/-! Explicit powers of the positive Gaussian variance. All constants below
are independent of the subsequently chosen time. -/
noncomputable section
namespace KM.Analysis.GenericSmoothing

lemma divide_mul_power {q : ℝ} (hq : 0 < q) (A e : ℝ) :
    (A/q)*q^e = A*q^(e-1) := by
  rw [Real.rpow_sub hq,Real.rpow_one]
  ring

lemma sqrt_div_mul_power {q : ℝ} (hq : 0 < q) (c A e : ℝ) :
    (c/Real.sqrt q)*(A*q^e) = (c*A)*q^(e-1/2) := by
  rw [Real.rpow_sub hq,← Real.sqrt_eq_rpow]
  ring

lemma holder_first_scale (d : ℕ) {q : ℝ} (hq : 0 < q) (H α : ℝ) :
    (H/q)*((d : ℝ)*q)^((1+α)/2) =
      (H*(d : ℝ)^((1+α)/2))*q^((α-1)/2) := by
  rw [Real.mul_rpow (Nat.cast_nonneg d) hq.le]
  calc
    _ = ((H*(d : ℝ)^((1+α)/2))/q)*q^((1+α)/2) := by ring
    _ = _ := by rw [divide_mul_power hq]; congr 2 <;> ring

lemma holder_second_scale (d : ℕ) {q : ℝ} (hq : 0 < q) (H α : ℝ) :
    (Real.sqrt (d : ℝ)/Real.sqrt q)*(H/q)*((d : ℝ)*q)^((1+α)/2) =
      (Real.sqrt (d : ℝ)*H*(d : ℝ)^((1+α)/2))*q^((α-2)/2) := by
  rw [mul_assoc,holder_first_scale d hq H α,sqrt_div_mul_power hq]
  congr 1
  · ring
  · congr 1
    ring

lemma holder_third_scale (d : ℕ) {q : ℝ} (hq : 0 < q) (H α : ℝ) :
    (Real.sqrt (d : ℝ)/Real.sqrt q)*(Real.sqrt (d : ℝ)/Real.sqrt q)*
      (H/q)*((d : ℝ)*q)^((1+α)/2) =
      ((d : ℝ)*H*(d : ℝ)^((1+α)/2))*q^((α-3)/2) := by
  have he : (Real.sqrt (d : ℝ)/Real.sqrt q)*(Real.sqrt (d : ℝ)/Real.sqrt q)*
      (H/q)*((d : ℝ)*q)^((1+α)/2) =
      (Real.sqrt (d : ℝ)/Real.sqrt q)*
        ((Real.sqrt (d : ℝ)/Real.sqrt q)*(H/q)*((d : ℝ)*q)^((1+α)/2)) := by ring
  rw [he,holder_second_scale d hq H α,sqrt_div_mul_power hq]
  have hc : Real.sqrt (d : ℝ)*(Real.sqrt (d : ℝ)*H*(d : ℝ)^((1+α)/2)) =
      (d : ℝ)*H*(d : ℝ)^((1+α)/2) := by
    calc
      _ = (Real.sqrt (d : ℝ))^2*H*(d : ℝ)^((1+α)/2) := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [hc]
  congr 2
  ring

lemma split_variance_power {q k : ℝ} (hq : 0 < q) (hk : 0 < k) (A e : ℝ) :
    A*(q/k)^e = (A*k^(-e))*q^e := by
  rw [Real.div_rpow hq.le hk.le,Real.rpow_neg hk.le]
  ring

#print axioms holder_second_scale
#print axioms holder_third_scale
end KM.Analysis.GenericSmoothing
