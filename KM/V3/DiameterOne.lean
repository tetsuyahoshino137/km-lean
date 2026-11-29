import KM.ProductTV
import KM.V3.Normal

noncomputable section

open scoped BigOperators
open Classical
namespace KM.V3.Prior.Data
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem diameterOne_of_mass (ht : D.TotalMassStatement) : D.DiameterOneStatement := by
  intro h σ σ'
  let E := D.elaboration h
  let K := (1-D.b) ^ (Fintype.card I-1) / D.totalMass
  letI : ∀ i, Fintype (D.Ty i) := fun i => inferInstance
  letI : Fintype D.Profile := inferInstanceAs (Fintype ((i : I) → D.Ty i))
  let w : (D.Small ⊕ D.Profile) → ℝ := Sum.elim (fun _ => K * D.fullMass)
    (fun t => if t ∈ D.originalEvent then 0 else D.priorMass t)
  let law (σ : D.Strategy) : (D.Small ⊕ D.Profile) → ActionProfile I A → ℝ :=
    Sum.elim (fun x => D.productAverage σ x.val) (fun t a => ∏ i, σ i (t i) (a i))
  have htpos : 0 ≤ D.totalMass := zero_le_one.trans (D.totalMass_ge_one ht)
  have hK : 0 ≤ K := div_nonneg (pow_nonneg (by linarith [D.b_lt_half]) _) htpos
  have hw (s : D.Small ⊕ D.Profile) : 0 ≤ w s := by
    cases s with
    | inl x => exact mul_nonneg hK D.fullMass_pos.le
    | inr t => change 0 ≤ if t ∈ D.originalEvent then 0 else D.priorMass t; split_ifs <;> first | rfl | exact h.1.1 _
  have hμ (aσ : D.Strategy) : E.outcomeMass aσ = actionMeasure w (law aσ) := by
    funext a
    rw [D.outcomeSplitStatement_proved h aσ a]
    unfold actionMeasure
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
    · apply Finset.sum_congr rfl
      intro t _
      change (if t ∈ D.originalEvent then 0 else _) = (if t ∈ D.originalEvent then 0 else _) * _
      by_cases hh : t ∈ D.originalEvent <;> simp [hh, law]
  let q x := tv (D.productAverage σ x) (D.productAverage σ' x)
  let M := sSup (Set.range fun s : D.Small => q s.val)
  have hM : 0 ≤ M := Real.sSup_nonneg (by rintro _ ⟨x,rfl⟩; exact tv_nonneg _ _)
  have hsup (x : D.Small) : q x.val ≤ M :=
    le_csSup (Set.finite_range (fun x : D.Small => q x.val)).bddAbove ⟨x,rfl⟩
  have hweight1 : (∑ x : D.Small, w (.inl x)) = E.prior.eventMass D.originalEvent := by
    change (∑ _ : D.Small, K * D.fullMass) = _
    rw [← Finset.mul_sum, D.eventMass_original h]
    dsimp [K, ProbSmall]
    ring
  have hweight2 : (∑ t : D.Profile, w (.inr t)) = 1 - E.prior.eventMass D.originalEvent := by
    have hmass := h.1.2
    change _ = 1 - (∑' t : D.Profile, if t ∈ D.originalEvent then D.priorMass t else 0)
    rw [tsum_fintype, ← hmass, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by
      change (if t ∈ D.originalEvent then 0 else _) = _ - (if t ∈ D.originalEvent then _ else _)
      by_cases hh : t ∈ D.originalEvent <;> simp [hh]
  have hB : (∑ x : D.Small, w (.inl x) * q x.val) ≤ M := by
    calc
      _ ≤ ∑ x : D.Small, w (.inl x) * M :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsup x) (hw _)
      _ ≤ M := by rw [← Finset.sum_mul, hweight1]; exact mul_le_of_le_one_left hM (E.prior.eventMass_le_one _)
  have hA : (∑ t : D.Profile, w (.inr t) * tv (law σ (.inr t)) (law σ' (.inr t))) ≤
      1 - E.prior.eventMass D.originalEvent := by
    rw [← hweight2]
    apply Finset.sum_le_sum
    intro t _
    have hprob (aσ : D.Strategy) : IsProbability (law aσ (.inr t)) := by
      let p := independentAction I A (fun j => aσ j (t j))
      exact ⟨p.nonneg, p.finite_total⟩
    exact mul_le_of_le_one_right (hw _) (tv_le_one (hprob _) (hprob _))
  rw [hμ, hμ]
  apply (tv_actionMeasure_le w (law σ) (law σ') hw).trans
  rw [Fintype.sum_sum_type]
  exact add_le_add hB hA

end KM.V3.Prior.Data
