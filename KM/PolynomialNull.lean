import Mathlib

/-! Fubini induction for `lem:null_zero_set`, 260908main5.tex lines 1013–1020. -/

noncomputable section
open MeasureTheory Filter

namespace KM.Geometry

theorem polynomial_eval_ne_zero_ae (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∀ᵐ x : ℝ, p.eval x ≠ 0 := by
  simpa only [ae_iff, not_not, Polynomial.IsRoot] using
    (Polynomial.finite_setOf_isRoot hp).measure_zero volume

theorem mvPolynomial_fin_eval_ne_zero_ae (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x : Fin n → ℝ, MvPolynomial.eval x p ≠ 0 := by
  induction n with
  | zero =>
    apply Filter.Eventually.of_forall
    intro x hx
    apply hp
    apply MvPolynomial.funext
    intro y
    have hy : y = x := Subsingleton.elim _ _
    simpa [hy] using hx
  | succ n ih =>
    let P := MvPolynomial.finSuccEquiv ℝ n p
    have hP : P ≠ 0 := by
      intro h
      apply hp
      exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [P] using h)
    have hcoeff : ∃ j, P.coeff j ≠ 0 := by
      by_contra! h
      apply hP
      ext j
      simp [h j]
    obtain ⟨j, hj⟩ := hcoeff
    have htail := ih (P.coeff j) hj
    have hprod : ∀ᵐ z : (Fin n → ℝ) × ℝ,
        MvPolynomial.eval (Fin.cons z.2 z.1) p ≠ 0 := by
      apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · filter_upwards [htail] with x hx
        have hmap : P.map (MvPolynomial.eval x) ≠ 0 := by
          intro h
          have hc := congrArg (fun f : Polynomial ℝ => f.coeff j) h
          simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
          exact hx hc
        simpa only [MvPolynomial.eval_eq_eval_mv_eval', P] using
          polynomial_eval_ne_zero_ae (P.map (MvPolynomial.eval x)) hmap
      · apply (isClosed_eq ?_ continuous_const).measurableSet.compl
        apply p.continuous_eval.comp
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using (continuous_snd : Continuous (fun z : (Fin n → ℝ) × ℝ => z.2))
        · simpa using (continuous_apply j).comp
            (continuous_fst : Continuous (fun z : (Fin n → ℝ) × ℝ => z.1))
    have hswap : ∀ᵐ z : ℝ × (Fin n → ℝ),
        MvPolynomial.eval (Fin.cons z.1 z.2) p ≠ 0 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
    have hsplit :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).quasiMeasurePreserving.ae hswap
    filter_upwards [hsplit] with x hx
    simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.cons_self_tail] using hx

theorem mvPolynomial_eval_ne_zero_ae {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    ∀ᵐ x : σ → ℝ, MvPolynomial.eval x p ≠ 0 := by
  let e := Fintype.equivFin σ
  have hren : MvPolynomial.rename e p ≠ 0 := by
    intro h
    apply hp
    exact (MvPolynomial.rename_injective e e.injective) (by simpa using h)
  have hfin := mvPolynomial_fin_eval_ne_zero_ae _ (MvPolynomial.rename e p) hren
  have h := (volume_measurePreserving_piCongrLeft
    (fun _ : Fin (Fintype.card σ) => ℝ) e).quasiMeasurePreserving.ae hfin
  filter_upwards [h] with x hx
  simpa [MvPolynomial.eval_rename, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, Function.comp_def] using hx

theorem mvPolynomial_zero_set_null {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    volume {x : σ → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  simpa only [ae_iff, not_not] using mvPolynomial_eval_ne_zero_ae p hp

def curryLinearEquiv (α β : Type*) :
    ((α × β) → ℝ) ≃ₗ[ℝ] (α → β → ℝ) :=
  { Equiv.curry α β ℝ with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The same zero-set theorem for rectangular payoff tables.  The change
from a single finite index to rows and columns is a linear equivalence;
Haar absolute continuity transports nullity through that equivalence. -/
theorem mvPolynomial_matrix_zero_set_null {α β : Type*} [Fintype α] [Fintype β]
    (p : MvPolynomial (α × β) ℝ) (hp : p ≠ 0) :
    volume {G : α → β → ℝ |
      MvPolynomial.eval (fun ac => G ac.1 ac.2) p = 0} = 0 := by
  let e := (curryLinearEquiv α β).symm.toContinuousLinearEquiv
  letI : SigmaFinite (volume.map e) :=
    (MeasurableEquiv.curry α β ℝ).symm.sigmaFinite_map
  letI : Measure.IsAddHaarMeasure (volume.map e) := e.isAddHaarMeasure_map volume
  have hq : Measure.QuasiMeasurePreserving e volume volume :=
    ⟨e.continuous.measurable,
      Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
  exact hq.preimage_null (mvPolynomial_zero_set_null p hp)

theorem mvPolynomial_payoff_zero_set_null {m k : ℕ}
    (p : MvPolynomial (Fin m × Fin k) ℝ) (hp : p ≠ 0) :
    volume {G : Fin m → Fin k → ℝ |
      MvPolynomial.eval (fun ac => G ac.1 ac.2) p = 0} = 0 :=
  mvPolynomial_matrix_zero_set_null p hp

end KM.Geometry
