import KM.PartA.Experiment
import KM.PartA.Grid
import KM.PartA.ShockBounds

/-! # The elaboration and its distance from the given game -/

noncomputable section
open Classical

namespace KM.PartA
open ShockBounds

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

theorem constructionStatement_proved (g : BaseGame I A) (W : ℝ) (H J : ℕ) :
    ConstructionStatement g W H J := by
  intro hJ
  letI : NeZero J := ⟨hJ.ne'⟩
  let p := rawPrior (Sig A J) H (Priv A J)
  have hp : IsProbability p := (experimentStatement_proved (Sig A J) H (Priv A J)).1
  let P : DiscreteProb (∀ j, Ty A H J j) :=
    ⟨p, hp.1, (hasSum_fintype _).summable, (tsum_fintype _).trans hp.2⟩
  have hm (i : I) (ti : Ty A H J i) :
      typeMarginal I P i ti = 1 / (Fintype.card (Ty A H J i) : ℝ) := by
    have hu := (conditionalTypesStatement_proved (Sig A J) H (Priv A J)).2.2 i ti
    refine Eq.trans ?_ hu
    rw [typeMarginal, event_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t i = ti <;> simp [ht, P, p]
  refine ⟨P.nonneg, P.summable_mass, P.total, ?_, hm, ?_⟩
  · intro i ti
    change 0 < typeMarginal I P i ti
    rw [hm]
    positivity
  · let f (x : I × ActionProfile I A × (∀ j, Ty A H J j)) :=
      |perturbed g W H J x.1 x.2.1 x.2.2|
    obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
    exact ⟨|M|, abs_nonneg _, fun i a t =>
      (hM (Set.mem_range_self (i,a,t))).trans (le_abs_self _)⟩

namespace ShockBounds

omit [Fintype I] [∀ i, Fintype (A i)] in
/-- Conditioning a quantity already determined by the observed type. -/
theorem constant_deviation (E : Elaboration I A) [Fintype E.State]
    (g : BaseGame I A) (i : I) (ti : E.Types i) (c : ℝ)
    (h : ∀ t : E.State, t i = ti → E.payoffDeviation g i t = c) :
    E.expectedDeviation g i ti = c := by
  have hp : 0 < E.marginal i ti := E.positive_marginal i ti
  rw [Elaboration.expectedDeviation, tsum_fintype, div_eq_iff hp.ne',
    mul_comm c, Elaboration.marginal, typeMarginal, event_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t i = ti
  · simp [ht, h t ht]
  · simp [ht]

variable {g : BaseGame I A} {W : ℝ} {H J : ℕ}

theorem normal_iff (hA : ∀ i, Nonempty (A i)) (v : ValidData g W H J)
    (η : ℝ) (i : I) (ti : Ty A H J i) :
    (gameA g W H J v).IsEtaNormal g η i ti ↔ ∀ a : A i, |shock W i a ti| ≤ η := by
  let E := gameA g W H J v
  letI : Fintype E.State := inferInstanceAs (Fintype (∀ j, Ty A H J j))
  letI : ∀ j, Nonempty (A j) := hA
  let x (a : ActionProfile I A) := |shock W i (a i) ti|
  have h (t : E.State) (ht : t i = ti) : E.payoffDeviation g i t = ⨆ a, x a := by
    change (⨆ a : ActionProfile I A, |g i a + shock W i (a i) (t i) - g i a|) = _
    simp only [ht, add_sub_cancel_left, x]
  change E.expectedDeviation g i ti ≤ η ↔ _
  rw [constant_deviation E g i ti _ h]
  constructor
  · intro he b
    let a : ActionProfile I A := fun j => Classical.choice (hA j)
    have hb := (le_ciSup (f := x) (Set.finite_range x).bddAbove
      (Function.update a i b)).trans he
    simpa only [x, Function.update_self] using hb
  · intro he
    exact ciSup_le fun a => he (a i)

/-- A single action of a single player, under the common prior. -/
theorem shock_tail (v : ValidData g W H J)
    (hb : ∀ r : Fin J, |grid W r| ≤ W / 2)
    (hr : ∀ r : Fin J, grid W r.rev = -grid W r)
    (hJ : 0 < J) (η : ℝ) (hη : 0 < η) (i : I) (a : A i) :
    (gameA g W H J v).prior.eventMass {t | η < |shock W i a (t i)|} ≤
      W ^ 2 / (4 * ((H : ℝ) + 1)) / η ^ 2 := by
  letI : NeZero J := ⟨hJ.ne'⟩
  let E := gameA g W H J v
  letI : Fintype E.State := inferInstanceAs (Fintype (∀ j, Ty A H J j))
  exact uniform_tail (T := Ty A H J i) E.prior (fun t : E.State => t i) (v.uniform i)
    (fun ti : Ty A H J i => shock W i a ti) _ η hη (shock_moments H hb hr a).2

theorem some_abnormal (hA : ∀ i, Nonempty (A i)) (hW : 0 < W) (hJ : 0 < J)
    (v : ValidData g W H J) (η : ℝ) (hη : 0 < η) :
    (gameA g W H J v).prior.eventMass
        {t | ∃ i, ¬ (gameA g W H J v).IsEtaNormal g η i (t i)} ≤
      (dimA A : ℝ) * W ^ 2 / (4 * ((H : ℝ) + 1) * η ^ 2) := by
  let E := gameA g W H J v
  letI : Fintype E.State := inferInstanceAs (Fintype (∀ j, Ty A H J j))
  obtain ⟨hcard, _, _, hb, hr, _⟩ := gridStatement_proved A W J hW hJ
  let B (t : E.State) := ∃ i, ¬ E.IsEtaNormal g η i (t i)
  let C (d : Σ i, A i) (t : E.State) := η < |shock W d.1 d.2 (t d.1)|
  have hc (t : E.State) (h : B t) : ∃ d, C d t := by
    obtain ⟨i, hi⟩ := h
    by_contra! hnone
    apply hi
    apply (normal_iff hA v η i (t i)).mpr
    exact fun a => le_of_not_gt (hnone ⟨i, a⟩)
  have h := union_bound E.prior B C hc _ (fun d => shock_tail v hb hr hJ η hη d.1 d.2)
  rw [hcard, div_div, ← mul_div_assoc] at h
  exact h

private theorem threshold {ε η N B : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hN : 0 < N) (h : B / (4 * ε * η ^ 2) ≤ N) : B / (4 * N * η ^ 2) ≤ ε := by
  apply (div_le_iff₀ (by positivity)).mpr
  exact ((div_le_iff₀ (by positivity)).mp h).trans_eq (by ring)

end ShockBounds

theorem elaborationStatement_proved (g : BaseGame I A) (W : ℝ) (H J : ℕ) :
    ElaborationStatement g W H J := by
  intro hA hW hJ v
  let E := gameA g W H J v
  letI : Fintype E.State := inferInstanceAs (Fintype (∀ j, Ty A H J j))
  have hb := some_abnormal hA hW hJ v
  refine ⟨fun i => inferInstanceAs (Finite (Ty A H J i)), normal_iff hA v, hb, ?_⟩
  intro ε η hε hη hN
  refine ⟨hε.le, hη.le, ?_⟩
  have he := (hb η hη).trans (threshold hε hη (by positivity) hN)
  have hs := complement_mass E.prior (fun t => ∀ i, E.IsEtaNormal g η i (t i))
  simp only [not_forall] at hs
  exact (sub_le_iff_le_add.mpr (hs.ge.trans (add_le_add le_rfl he)))

end KM.PartA
