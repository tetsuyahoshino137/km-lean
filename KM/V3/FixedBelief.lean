import KM.V3.GeometryTargets

noncomputable section

namespace KM.V3.Geometry

open MeasureTheory Set Filter
open scoped BigOperators

private def rowFunctional {B : Type} [Fintype B] (v : B → ℝ) : (B → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ c, w c * v c
  map_add' w w' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' s w := by simp [mul_assoc, Finset.mul_sum]

/-- Before normalization the positive weights form an open set. A nonzero row
difference cuts out a proper subspace of this unconstrained weight space. -/
private theorem separating_weights {B E : Type} [Fintype B] [Fintype E]
    (v : E → B → ℝ) (hv : Function.Injective v) :
    ∃ w : B → ℝ, (∀ c, 0 < w c) ∧ Function.Injective (fun a => ∑ c, w c * v a c) := by
  classical
  let P := {p : E × E // p.1 ≠ p.2}
  let L (p : P) := rowFunctional (v p.1.1 - v p.1.2)
  have hker (p : P) : (LinearMap.ker (L p)) ≠ ⊤ := by
    intro htop
    have hrow : v p.1.1 = v p.1.2 := by
      funext c
      let δ : B → ℝ := fun k => if k = c then 1 else 0
      have hδ : δ ∈ (LinearMap.ker (L p)) := htop.symm ▸ Submodule.mem_top
      change (∑ k, δ k * (v p.1.1 k - v p.1.2 k)) = 0 at hδ
      apply sub_eq_zero.mp
      simpa [δ, ite_mul] using hδ
    exact p.2 (hv hrow)
  have hsep : ∀ᵐ w : B → ℝ ∂volume, ∀ p : P, w ∉ (LinearMap.ker (L p)) := by
    rw [ae_all_iff]
    intro p
    exact ae_iff.mpr (by simpa using Measure.addHaar_submodule volume (LinearMap.ker (L p)) (hker p))
  let box : Set (B → ℝ) := ⋂ c : B, {w | 0 < w c}
  have hopen : IsOpen box := isOpen_iInter_of_finite fun c => isOpen_lt continuous_const (continuous_apply c)
  have hbox : box.Nonempty := ⟨fun _ => 1, mem_iInter.mpr fun _ => (show (0 : ℝ) < 1 from zero_lt_one)⟩
  obtain ⟨w, hw, hne⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (hopen.measure_pos volume hbox).ne' (ae_restrict_of_ae hsep)
  refine ⟨w, mem_iInter.mp hw, ?_⟩
  intro a b h
  by_contra hab
  apply hne ⟨(a,b), hab⟩
  change (∑ c, w c * (v a c - v b c)) = 0
  simpa [mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr h

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

omit [Fintype I] [∀ j, Fintype (A j)] in
private theorem insert_restrict (p : ActionProfile I A) (i : I) (a : A i) :
    insert i a (fun j => p j.1) = @Function.update I A (Classical.decEq I) p i a := by
  classical
  funext j
  by_cases hj : j = i
  · subst j; simp [insert]
  · simp [insert, hj]

theorem fixedBeliefStatement_proved : FixedBeliefStatement (I := I) (A := A) := by
  classical
  intro hA g hg
  have hrows (i : I) : Function.Injective (fun a : A i => fun c : Opp A i => g i (insert i a c)) := by
    intro a b hab
    by_contra hne
    apply hg
    refine ⟨i, a, b, hne, ?_⟩
    intro p
    simpa only [insert_restrict] using congrFun hab (fun j => p j.1)
  have hbelief (i : I) : ∃ q : DiscreteProb (Opp A i), Function.Injective (score g i q) := by
    letI : ∀ j, Nonempty (A j) := fun j => Fintype.card_pos_iff.mp (by have := hA j; omega)
    obtain ⟨w, hw, hinj⟩ := separating_weights _ (hrows i)
    let total := ∑ c, w c
    have htotal : 0 < total := Finset.sum_pos (fun c _ => hw c) Finset.univ_nonempty
    let q : DiscreteProb (Opp A i) := {
      mass := fun c => w c / total
      nonneg := fun c => div_nonneg (hw c).le htotal.le
      summable_mass := (hasSum_fintype _).summable
      total := by rw [tsum_fintype, ← Finset.sum_div]; exact div_self htotal.ne' }
    have hs (a : A i) : score g i q a = (∑ c, w c * g i (insert i a c)) / total := by
      simp [score, q, Finset.sum_div, div_mul_eq_mul_div]
    refine ⟨q, ?_⟩
    intro a b h
    rw [hs, hs] at h
    exact hinj ((div_left_inj' htotal.ne').mp h)
  choose q hq using hbelief
  exact ⟨q,hq⟩

end KM.V3.Geometry
