import KM.Nested.PriorSupport
import KM.Nested.Draw

/-! The bounded finite elaboration on the surviving labels. -/
noncomputable section
open Classical
namespace KM.Nested

variable {I : Type} (A : I → Type) (N J : ℕ) [Fintype I] [∀ i, Fintype (A i)]
variable (b : ℝ) [NeZero N] [NeZero J]

theorem mass_eq : MassStatement A N J b := by
  have h := rawMass_eq A N J b (fun _ => 1)
  simpa only [mul_one, draw_const (A := A) (N := N) (J := J) 1, extra, R] using h

theorem list_marginal : ListMarginalStatement A N J b := by
  intro i w
  unfold rawMarg
  rw [rawMass_eq A N J b (fun t => if t i = .inl w then 1 else 0),
    extra_fiber b i w _ (fun t h => if_neg h)]
  simp only [allLists, Sum.inl.injEq, draw_weight i w, meeting, if_true, mul_one]
  by_cases h : Regular b w
  · simp only [added, if_pos h, Lambda, mul_add, mul_one, Finset.mul_sum]
  · simp [added, h]

/-- The normalization is performed once, after summing all collisions. -/
theorem finite_experiment (g : BaseGame I A) : FiniteExperimentStatement A N J b g := by
  have hD := normalizer_pos A b N J
  let p : DiscreteProb (ActiveState A b N J) :=
    ⟨fun t => rawMass b (unpack t) / (1 + R A b N J),
      fun t => div_nonneg (rawMass_nonneg b _) hD.le, (hasSum_fintype _).summable, by
        have h := removal A N J b (fun _ => 1)
        simp only [mul_one] at h
        rw [tsum_fintype, ← Finset.sum_div, h, show _ = _ from mass_eq A N J b, div_self hD.ne']⟩
  have hm (i : I) (l : Active A b N J i) : 0 < typeMarginal I p i l := by
    rw [restricted_marginal p (fun _ => rfl)]
    exact div_pos l.property hD
  have hw (i : I) (w : Word A N J) : 0 < rawMarg b i (Sum.inl w) := by
    rw [list_marginal A N J b i w]
    exact mul_pos (list_weight_pos A N J) (list_denominator_pos b w)
  let u : I × ActionProfile I A × ActiveState A b N J → ℝ :=
    fun x => |tablePay g b x.1 x.2.1 (unpack x.2.2 x.1)|
  obtain ⟨M,hM⟩ := Finite.bddAbove_range u
  let E : Experiment g b N J :=
    ⟨p, fun _ => rfl, hm, hw, max M 0, le_max_right _ _,
      fun i a t => (hM (Set.mem_range_self (f := u) (i,a,t))).trans (le_max_left _ _)⟩
  exact ⟨E, fun i => inferInstanceAs (Finite (Active A b N J i))⟩

end KM.Nested
