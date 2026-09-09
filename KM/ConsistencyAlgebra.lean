import KM.TaylorHolder
import KM.LaplacianTrace

/-! The coefficient changes in the one-step consistency estimate.
Taylor and conditional-moment identities are connected in a later module;
this module proves the numerical/vector algebra without suppressing terms. -/
noncomputable section
namespace KM.Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma time_power_multiply {h γ : ℝ} (hh : 0 < h) : h*h^γ = h^(1+γ) := by
  rw [Real.rpow_add hh,Real.rpow_one]

lemma square_le_time_power {h γ : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) : h^2 ≤ h^(1+γ) := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge' hh hh1 (by linarith) (by linarith)

/-- All constants are fixed data; h is the subsequently selected time step.
The h² drift term is retained explicitly before absorption into h^(1+γ). -/
theorem coefficient_change_remainder_bound (d : ℕ)
    (V₀ V₁ Vt e : F) (D₀ D₁ : Space d →L[ℝ] F)
    (M₀ M₁ : Space d →L[ℝ] Space d →L[ℝ] F) (b : Space d)
    {h γ ν B Ct Cd Cm M Cs : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hB : 0 ≤ B) (hCd : 0 ≤ Cd) (hCm : 0 ≤ Cm) (hM : 0 ≤ M)
    (hb : ‖b‖ ≤ B) (hM₁ : ‖M₁‖ ≤ M)
    (htime : ‖V₁-V₀-h • Vt‖ ≤ Ct*h^(1+γ))
    (hfirst : ‖D₁-D₀‖ ≤ Cd*h^γ) (hsecond : ‖M₁-M₀‖ ≤ Cm*h^γ)
    (hspace : ‖e‖ ≤ Cs*h^(1+γ)) :
    ‖(V₁+h • D₁ b+(h^2/2) • M₁ b b+(ν^2*h/2) • traceBilinear d M₁+e)-
      (V₀+h • (Vt+D₀ b+(ν^2/2) • traceBilinear d M₀))‖ ≤
      (Ct+Cd*B+ν^2*(d : ℝ)*Cm/2+M*B^2/2+Cs)*h^(1+γ) := by
  have hp := Real.rpow_nonneg hh.le γ
  have hd : ‖h • (D₁-D₀) b‖ ≤ (Cd*B)*h^(1+γ) := by
    calc
      _ = h*‖(D₁-D₀) b‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
      _ ≤ h*(‖D₁-D₀‖*‖b‖) := mul_le_mul_of_nonneg_left ((D₁-D₀).le_opNorm b) hh.le
      _ ≤ h*((Cd*h^γ)*B) := by gcongr
      _ = _ := by rw [← time_power_multiply hh]; ring
  have hm : ‖(ν^2*h/2) • (traceBilinear d M₁-traceBilinear d M₀)‖ ≤
      (ν^2*(d : ℝ)*Cm/2)*h^(1+γ) := by
    calc
      _ = (ν^2*h/2)*‖traceBilinear d M₁-traceBilinear d M₀‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      _ ≤ (ν^2*h/2)*((d : ℝ)*‖M₁-M₀‖) :=
        mul_le_mul_of_nonneg_left (traceBilinear_difference_bound d M₁ M₀) (by positivity)
      _ ≤ (ν^2*h/2)*((d : ℝ)*(Cm*h^γ)) := by gcongr
      _ = _ := by rw [← time_power_multiply hh]; ring
  have hq : ‖(h^2/2) • M₁ b b‖ ≤ (M*B^2/2)*h^(1+γ) := by
    calc
      _ = (h^2/2)*‖M₁ b b‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      _ ≤ (h^2/2)*(‖M₁‖*‖b‖*‖b‖) :=
        mul_le_mul_of_nonneg_left (bilinear_norm_le d M₁ b b) (by positivity)
      _ ≤ (h^2/2)*(M*B*B) := by gcongr
      _ = (M*B^2/2)*h^2 := by ring
      _ ≤ (M*B^2/2)*h^(1+γ) :=
        mul_le_mul_of_nonneg_left (square_le_time_power hh.le hh1 hγ hγ1) (by positivity)
  have heq : (V₁+h • D₁ b+(h^2/2) • M₁ b b+(ν^2*h/2) • traceBilinear d M₁+e)-
      (V₀+h • (Vt+D₀ b+(ν^2/2) • traceBilinear d M₀)) =
      (V₁-V₀-h • Vt)+h • (D₁-D₀) b+
        (ν^2*h/2) • (traceBilinear d M₁-traceBilinear d M₀)+(h^2/2) • M₁ b b+e := by
    rw [ContinuousLinearMap.sub_apply]
    module
  rw [heq]
  calc
    _ ≤ ‖V₁-V₀-h • Vt‖+‖h • (D₁-D₀) b‖+
        ‖(ν^2*h/2) • (traceBilinear d M₁-traceBilinear d M₀)‖+
        ‖(h^2/2) • M₁ b b‖+‖e‖ := by
      exact (norm_add_le _ _).trans (add_le_add_right
        ((norm_add_le _ _).trans (add_le_add_right
          ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)) _)
    _ ≤ _ := by nlinarith [htime,hd,hm,hq,hspace]

#print axioms coefficient_change_remainder_bound
end KM.Analysis
