import KM.ConsistencyAlgebra
import KM.IndexedLaplacian

noncomputable section
namespace KM.Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All constants are fixed data; h is the subsequently selected time step.
The h² drift term is retained explicitly before absorption into h^(1+γ). -/
theorem coefficient_change_remainder_bound_on (D : Type) [Fintype D]
    (V₀ V₁ Vt e : F) (D₀ D₁ : EuclideanSpace ℝ D →L[ℝ] F)
    (M₀ M₁ : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F) (b : EuclideanSpace ℝ D)
    {h γ ν B Ct Cd Cm M Cs : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hB : 0 ≤ B) (hCd : 0 ≤ Cd) (hCm : 0 ≤ Cm) (hM : 0 ≤ M)
    (hb : ‖b‖ ≤ B) (hM₁ : ‖M₁‖ ≤ M)
    (htime : ‖V₁-V₀-h • Vt‖ ≤ Ct*h^(1+γ))
    (hfirst : ‖D₁-D₀‖ ≤ Cd*h^γ) (hsecond : ‖M₁-M₀‖ ≤ Cm*h^γ)
    (hspace : ‖e‖ ≤ Cs*h^(1+γ)) :
    ‖(V₁+h • D₁ b+(h^2/2) • M₁ b b+(ν^2*h/2) • traceBilinearOn D M₁+e)-
      (V₀+h • (Vt+D₀ b+(ν^2/2) • traceBilinearOn D M₀))‖ ≤
      (Ct+Cd*B+ν^2*(Fintype.card D : ℝ)*Cm/2+M*B^2/2+Cs)*h^(1+γ) := by
  have hp := Real.rpow_nonneg hh.le γ
  have hd : ‖h • (D₁-D₀) b‖ ≤ (Cd*B)*h^(1+γ) := by
    calc
      _ = h*‖(D₁-D₀) b‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
      _ ≤ h*(‖D₁-D₀‖*‖b‖) := mul_le_mul_of_nonneg_left ((D₁-D₀).le_opNorm b) hh.le
      _ ≤ h*((Cd*h^γ)*B) := by gcongr
      _ = _ := by rw [← time_power_multiply hh]; ring
  have hm : ‖(ν^2*h/2) • (traceBilinearOn D M₁-traceBilinearOn D M₀)‖ ≤
      (ν^2*(Fintype.card D : ℝ)*Cm/2)*h^(1+γ) := by
    calc
      _ = (ν^2*h/2)*‖traceBilinearOn D M₁-traceBilinearOn D M₀‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      _ ≤ (ν^2*h/2)*((Fintype.card D : ℝ)*‖M₁-M₀‖) :=
        mul_le_mul_of_nonneg_left (traceBilinearOn_difference_bound D M₁ M₀) (by positivity)
      _ ≤ (ν^2*h/2)*((Fintype.card D : ℝ)*(Cm*h^γ)) := by gcongr
      _ = _ := by rw [← time_power_multiply hh]; ring
  have hq : ‖(h^2/2) • M₁ b b‖ ≤ (M*B^2/2)*h^(1+γ) := by
    calc
      _ = (h^2/2)*‖M₁ b b‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      _ ≤ (h^2/2)*(‖M₁‖*‖b‖*‖b‖) :=
        mul_le_mul_of_nonneg_left (bilinear_norm_le_on D M₁ b b) (by positivity)
      _ ≤ (h^2/2)*(M*B*B) := by gcongr
      _ = (M*B^2/2)*h^2 := by ring
      _ ≤ (M*B^2/2)*h^(1+γ) :=
        mul_le_mul_of_nonneg_left (square_le_time_power hh.le hh1 hγ hγ1) (by positivity)
  have heq : (V₁+h • D₁ b+(h^2/2) • M₁ b b+(ν^2*h/2) • traceBilinearOn D M₁+e)-
      (V₀+h • (Vt+D₀ b+(ν^2/2) • traceBilinearOn D M₀)) =
      (V₁-V₀-h • Vt)+h • (D₁-D₀) b+
        (ν^2*h/2) • (traceBilinearOn D M₁-traceBilinearOn D M₀)+(h^2/2) • M₁ b b+e := by
    rw [ContinuousLinearMap.sub_apply]
    module
  rw [heq]
  calc
    _ ≤ ‖V₁-V₀-h • Vt‖+‖h • (D₁-D₀) b‖+
        ‖(ν^2*h/2) • (traceBilinearOn D M₁-traceBilinearOn D M₀)‖+
        ‖(h^2/2) • M₁ b b‖+‖e‖ := by
      exact (norm_add_le _ _).trans (add_le_add_right
        ((norm_add_le _ _).trans (add_le_add_right
          ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)) _)
    _ ≤ _ := by nlinarith [htime,hd,hm,hq,hspace]


#print axioms coefficient_change_remainder_bound_on
end KM.Analysis
