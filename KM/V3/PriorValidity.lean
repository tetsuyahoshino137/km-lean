import KM.V3.Mixture
import KM.V3.SmallComponent
import KM.V3.LargeComponent
import KM.V3.ComparisonComponent
import KM.V3.SignalComponent
import KM.V3.NoiseExperiment

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem totalMassStatement_proved : D.TotalMassStatement :=
  ⟨D.total_pi1_of_bias D.bias_probability, D.total_pi2, D.total_pi3, D.total_pi4⟩

theorem components_nonneg (t : D.Profile) :
    0 ≤ D.pi1 t ∧ 0 ≤ D.pi2 t ∧ 0 ≤ D.pi3 t ∧ 0 ≤ D.pi4 t := by
  letI := D.original_nonempty
  have hb1 : 0 < 1 - D.b := by linarith [D.b_lt_half]
  refine ⟨Finset.sum_nonneg (fun x _ => mul_nonneg (div_nonneg D.fullMass_pos.le hb1.le)
    (Finset.prod_nonneg fun j _ => (D.lambda_isProbability x j (D.bias_probability x j)).1 _)),
    ?_, ?_, ?_⟩
  · unfold pi2
    split_ifs
    · exact div_nonneg D.fullMass_pos.le (by positivity)
    · rfl
  · unfold pi3
    split_ifs with ht
    · obtain ⟨i, j, hji, x, r, l, _⟩ := ht
      exact (D.kappa_pos x).le
    · rfl
  · unfold pi4
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun c _ => ?_
    split_ifs
    · have hs : 0 ≤ signal o.2.2 := by unfold signal; positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg D.b_pos.le hs) (D.refMarginal_pos o).le)
        ((D.q0 i).nonneg c)
    · rfl

theorem pi_nonneg (t : D.Profile) : 0 ≤ D.pi t := by
  obtain ⟨h1,h2,h3,h4⟩ := D.components_nonneg t
  unfold pi
  linarith

private theorem positive_comparisonProfile (i j : I) (hj : j ≠ i)
    (x : D.Large) (r : Fin D.J) (l : Cut A j) :
    0 < D.pi (D.comparisonProfile i j hj x r l (D.threshold j x i hj.symm r)) := by
  let t := D.comparisonProfile i j hj x r l (D.threshold j x i hj.symm r)
  have ht : D.comparisonSupport t := D.comparisonSupport_profile _ _ _ _ _ _ _ (Or.inr rfl)
  have h3 : 0 < D.pi3 t := by rw [pi3, if_pos ht]; exact D.kappa_pos x
  obtain ⟨h1,h2,_,h4⟩ := D.components_nonneg t
  change 0 < D.pi t
  unfold pi
  linarith

private theorem positive_original (i : I) (o : D.Original) :
    ∃ t : D.Profile, t i = D.orig i o ∧ 0 < D.pi t := by
  have hc : ∃ c, 0 < D.q0 i c := by
    by_contra! hn
    have hz := (D.q0 i).finite_total
    have he (c) : D.q0 i c = 0 := le_antisymm (hn c) ((D.q0 i).nonneg c)
    simp only [he, Finset.sum_const_zero, zero_ne_one] at hz
  obtain ⟨c,hc⟩ := hc
  let t := D.signalProfile i o c
  have ht : D.signalSupport t i o c := (D.signalSupport_iff t i o c).mpr rfl
  refine ⟨t, ht.1, ?_⟩
  have hs : 0 < signal o.2.2 := by
    unfold signal
    exact div_pos (by positivity) (Nat.cast_pos.mpr D.J_pos)
  have h4 : 0 < D.pi4 t := by
    rw [D.signalFormulaStatement_proved.1 t i o c ht]
    exact mul_pos (mul_pos (mul_pos D.b_pos hs) (D.refMarginal_pos o)) hc
  obtain ⟨h1,h2,h3,_⟩ := D.components_nonneg t
  unfold pi
  linarith

private theorem positive_commit (x : D.Small) (i : I) (a : A i) :
    ∃ t : D.Profile, t i = D.commit i a ∧ 0 < D.pi t := by
  let as : ActionProfile I A := Function.update D.designatedZero i a
  let t : D.Profile := fun j => D.commit j (as j)
  have hb1 : 0 < 1 - D.b := by linarith [D.b_lt_half]
  have hν : 0 ≤ D.nu := by unfold nu Geometry.nu; positivity
  have hb (y : D.Small) (j : I) : 0 < D.lambda y j (t j) :=
    mul_pos D.b_pos (bias_positive _ _ D.b_pos (by linarith [D.b_lt_half]) hν y.val y.property j (as j))
  have h1 : 0 < D.pi1 t := by
    apply lt_of_lt_of_le (mul_pos (div_pos D.fullMass_pos hb1) (Finset.prod_pos fun j _ => hb x j))
    exact Finset.single_le_sum (fun y _ => (mul_pos (div_pos D.fullMass_pos hb1)
      (Finset.prod_pos fun j _ => hb y j)).le) (Finset.mem_univ x)
  refine ⟨t, by simp [t, as], ?_⟩
  obtain ⟨_,h2,h3,h4⟩ := D.components_nonneg t
  unfold pi
  linarith

theorem positive_state (xsmall : D.Small) (i : I) (ti : D.Ty i) :
    ∃ t : D.Profile, t i = ti ∧ 0 < D.pi t := by
  rcases ti with o | a | ⟨x,j,r⟩ | ⟨j,x,r,l⟩
  · exact D.positive_original i o
  · exact D.positive_commit xsmall i a
  · let l : Cut A i := ⟨0,by have := D.hA i; omega⟩
    let t := D.comparisonProfile j.val i j.property.symm x r l (D.threshold i x j.val j.property r)
    refine ⟨t, ?_, D.positive_comparisonProfile j.val i j.property.symm x r l⟩
    simp [t, comparisonProfile, Function.update_of_ne j.property.symm, threshold]
  · let t := D.comparisonProfile i j.val j.property x r l (D.threshold j.val x i j.property.symm r)
    refine ⟨t, ?_, D.positive_comparisonProfile i j.val j.property x r l⟩
    simp [t, comparisonProfile, compare]

theorem valid_of_small (xsmall : D.Small) : D.Valid := by
  let t : D.Profile := fun j => D.commit j (D.designatedZero j)
  letI : Nonempty I := Fintype.card_pos_iff.mp (by have := D.hI; omega)
  obtain ⟨w,_,hw⟩ := D.positive_state xsmall (Classical.choice inferInstance) (t _)
  have hT : 0 < D.totalMass := hw.trans_le
    (Finset.single_le_sum (fun t _ => D.pi_nonneg t) (Finset.mem_univ w))
  have hmass : ∀ t, 0 ≤ D.priorMass t := fun t => div_nonneg (D.pi_nonneg t) hT.le
  refine ⟨⟨hmass, ?_⟩, ?_, ?_⟩
  · unfold priorMass
    rw [← Finset.sum_div]
    exact div_self hT.ne'
  · intro i ti
    obtain ⟨s,hs,hp⟩ := D.positive_state xsmall i ti
    have hterm : 0 < (if s i = ti then D.priorMass s else 0) := by
      rw [if_pos hs]
      exact div_pos hp hT
    exact hterm.trans_le (Finset.single_le_sum (f := fun t : D.Profile => if t i = ti then D.priorMass t else 0)
      (fun s _ => by by_cases hs : s i = ti <;> simp [hs, hmass])
      (Finset.mem_univ s))
  · let M := ∑ i : I, ∑ a : ActionProfile I A, ∑ t : D.Profile, |D.payoff i a t|
    refine ⟨M, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    intro i a t
    exact (Finset.single_le_sum (fun t _ => abs_nonneg (D.payoff i a t)) (Finset.mem_univ t)).trans
      ((Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun t _ => abs_nonneg (D.payoff i a t))
        (Finset.mem_univ a)).trans (Finset.single_le_sum (fun i _ =>
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun t _ => abs_nonneg (D.payoff i a t))
            (Finset.mem_univ i)))

theorem construction_of_small (x : D.Small) : D.ConstructionStatement := by
  refine ⟨D.valid_of_small x, ?_⟩
  intro h i
  exact inferInstanceAs (Finite (D.Ty i))

theorem constructionStatement_proved : D.ConstructionStatement := by
  have hs := (Geometry.smallNoiseStatement_proved (A := A) D.b D.hA D.b_pos
    D.b_lt_half D.N D.J D.N_pos D.J_pos).1
  rw [← D.probLarge_eq] at hs
  exact D.construction_of_small (Classical.choice (D.small_nonempty hs))

end KM.V3.Prior.Data
