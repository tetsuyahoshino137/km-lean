import KM.FiniteLabelScores

/-! A common midpoint output label implements an arbitrary correlated
joint target distribution. This closes the numerical and incentive argument;
a concrete elaboration must still discharge the displayed input premises. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace KM.OutputLabels
open scoped BigOperators

local instance jointQuantileDecidable (p : Prop) : Decidable p := Classical.propDecidable p

private theorem probability_comp_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (p : B → ℝ) (hp : IsProbability p) : IsProbability (p ∘ e) := by
  refine ⟨fun a => hp.1 (e a),?_⟩
  exact (e.sum_comp p).trans hp.2

private theorem tv_comp_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (p q : B → ℝ) : tv (p ∘ e) (q ∘ e) = tv p q := by
  unfold tv
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun b => |p b-q b|)]

variable {J : Type} [Fintype J] {B : J → Type} [∀ j, Fintype (B j)]

/-- No product restriction is placed on r. Every player uses the same
output label, and arbitrary mixing at unclean labels is included. -/
theorem joint_quantile_tv_bound {K Θ : ℕ} (c : Fin (K+1) ≃ (∀ j, B j))
    (r : (∀ j, B j) → ℝ) (hr : IsProbability r) (hΘ : 0 < Θ)
    {γ : ℝ} (hγ : 0 ≤ γ) (Fhat : Fin K → ℝ) (D : Fin Θ → Fin K → ℝ)
    (q : Fin Θ → ∀ j, B j → ℝ) (hq : ∀ m j, IsProbability (q m j))
    (happrox : ∀ l, |Fhat l-cumulative (r ∘ c) (l.val+1)| ≤ γ)
    (hD : ∀ m l, BinaryBestResponse (D m l) (Fhat l-midpoint Θ m.val))
    (hBR : ∀ m j a, 0 < q m j a → ∀ b,
      finiteLabelScore (fun l => c l j) (D m) b ≤ finiteLabelScore (fun l => c l j) (D m) a) :
    tv (labelMixture (fun _ : Fin Θ => 1/(Θ : ℝ)) q) r ≤
      2*(K : ℝ)*γ+3*(K : ℝ)/Θ := by
  let r' := r ∘ c
  have hr' : IsProbability r' := probability_comp_equiv c r hr
  let q' : Fin Θ → Fin (K+1) → ℝ := fun m => jointLaw (q m) ∘ c
  have hq' : ∀ m, IsProbability (q' m) := fun m =>
    probability_comp_equiv c (jointLaw (q m)) (jointLaw_isProbability (q m) (hq m))
  have hclean : ∀ m, m ∉ uncleanLabels Θ
      (fun a : Fin K => cumulative r' (a.val+1)) γ →
      q' m = fun a => if a=quantileIndex r' hr' (midpoint Θ m.val) (midpoint_lt_one hΘ m) then 1 else 0 := by
    intro m hm
    let p := quantileIndex r' hr' (midpoint Θ m.val) (midpoint_lt_one hΘ m)
    have hflag := clean_flags_are_quantile r' hr' Θ hΘ γ m hm Fhat (flags (D m)) happrox (by
      intro a
      simpa only [flags,dif_pos a.isLt] using hD m a)
    have hf : ∀ l : Fin K, D m l = if p.val ≤ l.val then 1 else 0 := by
      intro l
      simpa only [flags,dif_pos l.isLt,p] using hflag l.val l.isLt
    funext a
    have hj := clean_finite_joint_law c p (D m) hf (q m) (hq m) (hBR m) (c a)
    simpa only [q',Function.comp_apply,c.injective.eq_iff,p] using hj
  have ht := output_label_error_bound r' hr' Θ hΘ γ hγ q' hq' hclean
  have heq : actionMeasure (fun _ : Fin Θ => 1/(Θ : ℝ)) q' =
      labelMixture (fun _ : Fin Θ => 1/(Θ : ℝ)) q ∘ c := rfl
  rw [heq,tv_comp_equiv] at ht
  exact ht

/-- Choose positive circuit tolerance first, then a positive number of
labels. The coefficients depend only on the finite target enumeration and
requested TV tolerance. The case K=0 is included. -/
theorem exists_joint_quantile_parameters (K : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ Θ : ℕ, 0 < Θ ∧
      2*(K : ℝ)*γ+3*(K : ℝ)/Θ < α := by
  let γ := α/(4*((K : ℝ)+1))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨Θ,hΘ⟩ := exists_nat_gt (max (0 : ℝ) (6*(K : ℝ)/α))
  have hΘr : 0 < (Θ : ℝ) := (le_max_left _ _).trans_lt hΘ
  have hΘn : 0 < Θ := Nat.cast_pos.mp hΘr
  have hlarge : 6*(K : ℝ)/α < Θ := (le_max_right _ _).trans_lt hΘ
  have hfirst : 2*(K : ℝ)*γ < α/2 := by
    dsimp [γ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 4*((K : ℝ)+1))).mpr
    nlinarith
  have hsecond : 3*(K : ℝ)/(Θ : ℝ) < α/2 := by
    apply (div_lt_iff₀ hΘr).mpr
    have hmul := (div_lt_iff₀ hα).mp hlarge
    nlinarith
  exact ⟨γ,hγ,Θ,hΘn,by linarith⟩

/-- A tolerance version for all numerical inputs satisfying the same
chosen precision. All admissible flag and final-player mixing is quantified
universally after the parameters are chosen. -/
theorem exists_joint_quantile_precision {K : ℕ} (c : Fin (K+1) ≃ (∀ j, B j))
    (r : (∀ j, B j) → ℝ) (hr : IsProbability r) {α : ℝ} (hα : 0 < α) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ Θ : ℕ, 0 < Θ ∧
      ∀ (Fhat : Fin K → ℝ) (D : Fin Θ → Fin K → ℝ) (q : Fin Θ → ∀ j, B j → ℝ),
        (∀ m j, IsProbability (q m j)) →
        (∀ l, |Fhat l-cumulative (r ∘ c) (l.val+1)| ≤ γ) →
        (∀ m l, BinaryBestResponse (D m l) (Fhat l-midpoint Θ m.val)) →
        (∀ m j a, 0 < q m j a → ∀ b,
          finiteLabelScore (fun l => c l j) (D m) b ≤ finiteLabelScore (fun l => c l j) (D m) a) →
        tv (labelMixture (fun _ : Fin Θ => 1/(Θ : ℝ)) q) r < α := by
  obtain ⟨γ,hγ,Θ,hΘ,hbound⟩ := exists_joint_quantile_parameters K hα
  refine ⟨γ,hγ,Θ,hΘ,?_⟩
  intro Fhat D q hq ha hD hBR
  exact (joint_quantile_tv_bound c r hr hΘ hγ.le Fhat D q hq ha hD hBR).trans_lt hbound

#print axioms joint_quantile_tv_bound
#print axioms exists_joint_quantile_parameters
#print axioms exists_joint_quantile_precision
end KM.OutputLabels
