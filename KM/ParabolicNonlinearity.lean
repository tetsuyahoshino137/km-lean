import KM.BoundedC1

/-! The nonlinear estimate in the local parabolic argument (1590–1596).
The Lipschitz drift is never differentiated. -/
noncomputable section
namespace KM.Analysis
open scoped BoundedContinuousFunction NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem operator_difference_bound (U W : E →L[ℝ] E) (a b : E) :
    ‖U a-W b‖ ≤ ‖U-W‖*‖a‖+‖W‖*‖a-b‖ := by
  have heq : U a-W b = (U-W) a + W (a-b) := by
    simp only [ContinuousLinearMap.sub_apply, map_sub]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add ((U-W).le_opNorm a) (W.le_opNorm (a-b)))

def nonlinearMap (f : E →ᵇ E) (u : BoundedC1 E) : E →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => u.val.2 x (f (u.val.1 x)))
    (u.val.2.continuous.clm_apply (f.continuous.comp u.val.1.continuous))
    (‖u.val.2‖*‖f‖)
    (fun x => (u.val.2 x).le_opNorm _ |>.trans
      (mul_le_mul (u.val.2.norm_coe_le_norm x) (f.norm_coe_le_norm _) (norm_nonneg _)
        (by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg)))

theorem nonlinearMap_bound (f : E →ᵇ E) (u : BoundedC1 E) :
    ‖nonlinearMap f u‖ ≤ ‖u.val.2‖*‖f‖ := by
  apply BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
  apply mul_nonneg <;> rw [BoundedContinuousFunction.norm_def] <;> exact dist_nonneg

theorem nonlinearMap_difference_bound (f : E →ᵇ E) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (u w : BoundedC1 E) {R : ℝ}
    (hR : ‖w.val.2‖ ≤ R) (x : E) :
    ‖nonlinearMap f u x-nonlinearMap f w x‖ ≤
      ‖f‖*‖u.val.2-w.val.2‖ + (L : ℝ)*R*‖u.val.1-w.val.1‖ := by
  have hDu : ‖u.val.2 x-w.val.2 x‖ ≤ ‖u.val.2-w.val.2‖ :=
    (u.val.2-w.val.2).norm_coe_le_norm x
  have hDw : ‖w.val.2 x‖ ≤ R := (w.val.2.norm_coe_le_norm x).trans hR
  have hu : ‖u.val.1 x-w.val.1 x‖ ≤ ‖u.val.1-w.val.1‖ :=
    (u.val.1-w.val.1).norm_coe_le_norm x
  have hfu : ‖f (u.val.1 x)‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  have hdiff : ‖f (u.val.1 x)-f (w.val.1 x)‖ ≤ (L : ℝ)*‖u.val.1-w.val.1‖ := by
    have h := hLip.dist_le_mul (u.val.1 x) (w.val.1 x)
    simp only [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hu L.coe_nonneg)
  have hnorm : 0 ≤ ‖u.val.2-w.val.2‖ := by
    rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  have hR0 : 0 ≤ R := (norm_nonneg (w.val.2 x)).trans hDw
  calc
    ‖nonlinearMap f u x-nonlinearMap f w x‖ ≤
        ‖u.val.2 x-w.val.2 x‖*‖f (u.val.1 x)‖+
        ‖w.val.2 x‖*‖f (u.val.1 x)-f (w.val.1 x)‖ :=
      operator_difference_bound _ _ _ _
    _ ≤ ‖u.val.2-w.val.2‖*‖f‖+R*((L : ℝ)*‖u.val.1-w.val.1‖) :=
      add_le_add (mul_le_mul hDu hfu (norm_nonneg _) hnorm)
        (mul_le_mul hDw hdiff (norm_nonneg _) hR0)
    _ = _ := by ring


/-- Spatial variation of the actual nonlinear term. Only the Lipschitz bound
on f is used; no derivative of the drift is introduced. -/
theorem nonlinearMap_spatial_difference_bound (f : E →ᵇ E) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (u : BoundedC1 E) (x y : E) :
    ‖nonlinearMap f u x-nonlinearMap f u y‖ ≤
      ‖f‖*‖u.val.2 x-u.val.2 y‖ + (L : ℝ)*‖u.val.2‖*‖u.val.1 x-u.val.1 y‖ := by
  have hfu : ‖f (u.val.1 x)‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  have hdu : ‖u.val.2 y‖ ≤ ‖u.val.2‖ := u.val.2.norm_coe_le_norm y
  have hLip' : ‖f (u.val.1 x)-f (u.val.1 y)‖ ≤ (L : ℝ)*‖u.val.1 x-u.val.1 y‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul (u.val.1 x) (u.val.1 y)
  have hDu0 : 0 ≤ ‖u.val.2‖ := by
    rw [BoundedContinuousFunction.norm_def]
    exact dist_nonneg
  calc
    _ ≤ ‖u.val.2 x-u.val.2 y‖*‖f (u.val.1 x)‖+
        ‖u.val.2 y‖*‖f (u.val.1 x)-f (u.val.1 y)‖ := operator_difference_bound _ _ _ _
    _ ≤ ‖u.val.2 x-u.val.2 y‖*‖f‖+‖u.val.2‖*((L : ℝ)*‖u.val.1 x-u.val.1 y‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hfu (norm_nonneg _))
        (mul_le_mul hdu hLip' (norm_nonneg _) hDu0)
    _ = _ := by ring

/-- The nonlinearity has global uniform continuity for every actual bounded
uniformly C1 input. This is proved from its spatial estimate and the two
moduli of u and Du, rather than storing uniform continuity as an extra field. -/
theorem nonlinearMap_uniformContinuous (f : E →ᵇ E) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (u : BoundedC1 E) : UniformContinuous (nonlinearMap f u) := by
  have hf0 : 0 ≤ ‖f‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  have hDu0 : 0 ≤ ‖u.val.2‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  let R : ℝ := 1+‖f‖+(L : ℝ)*‖u.val.2‖
  have hR : 0 < R := by dsimp [R]; positivity
  have hfR : ‖f‖ ≤ R := by dsimp [R]; nlinarith [L.coe_nonneg]
  have hDuR : (L : ℝ)*‖u.val.2‖ ≤ R := by dsimp [R]; linarith
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have he : 0 < ε/(2*R) := div_pos hε (by positivity)
  obtain ⟨δu, hδu, hu⟩ := Metric.uniformContinuous_iff.mp u.property.1 (ε/(2*R)) he
  obtain ⟨δD, hδD, hD⟩ := Metric.uniformContinuous_iff.mp u.property.2.1 (ε/(2*R)) he
  refine ⟨min δu δD, lt_min hδu hδD, fun {x y} hxy => ?_⟩
  have hux : ‖u.val.1 x-u.val.1 y‖ < ε/(2*R) := by
    simpa only [dist_eq_norm] using hu (hxy.trans_le (min_le_left _ _))
  have hDx : ‖u.val.2 x-u.val.2 y‖ < ε/(2*R) := by
    simpa only [dist_eq_norm] using hD (hxy.trans_le (min_le_right _ _))
  rw [dist_eq_norm]
  calc
    _ ≤ ‖f‖*‖u.val.2 x-u.val.2 y‖+(L : ℝ)*‖u.val.2‖*‖u.val.1 x-u.val.1 y‖ :=
      nonlinearMap_spatial_difference_bound f hLip u x y
    _ ≤ R*‖u.val.2 x-u.val.2 y‖+R*‖u.val.1 x-u.val.1 y‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hfR (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hDuR (norm_nonneg _))
    _ < R*(ε/(2*R))+R*(ε/(2*R)) :=
      add_lt_add (mul_lt_mul_of_pos_left hDx hR) (mul_lt_mul_of_pos_left hux hR)
    _ = ε := by field_simp [ne_of_gt hR]; ring

#print axioms nonlinearMap_spatial_difference_bound
#print axioms nonlinearMap_uniformContinuous

#print axioms nonlinearMap_bound
#print axioms nonlinearMap_difference_bound
end KM.Analysis
