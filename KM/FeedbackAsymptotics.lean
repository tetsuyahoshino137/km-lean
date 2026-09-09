import KM.FeedbackDiameter

/-!
# Fixed-parameter decay and selection of a finite noise-tree size

Source: `260908main5.tex`, lines 693–700, 737–747 and the choice of N in
lines 769–787. PDE existence and regularity remain explicit inputs.
-/
noncomputable section
namespace KM.ConditionalComparison
open NoisePrior NoiseMoments TimeAgentFeedback TimeAgentDynamics Filter Topology

theorem inverse_nat_tendsto_zero :
    Tendsto (fun N : ℕ => 1/(N : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa only [one_div] using tendsto_inv_atTop_zero.comp hn

theorem inverse_nat_power_tendsto_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun N : ℕ => (1/(N : ℝ))^γ) atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa only [one_div,Real.rpow_neg_eq_inv_rpow] using (tendsto_rpow_neg_atTop hγ).comp hn

theorem eventually_positive_small_grid (C₀ : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ (1/(N : ℝ))*C₀ ≤ 1/2 := by
  have hlim : Tendsto (fun N : ℕ => (1/(N : ℝ))*C₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using inverse_nat_tendsto_zero.mul_const C₀
  filter_upwards [eventually_gt_atTop (0 : ℕ),hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)]
    with N hN hs
  exact ⟨hN,hs.le⟩

variable {I : Type} [Fintype I] {Act : I → Type} [∀ i, Fintype (Act i)]
  [∀ i, Nonempty (Act i)]
local instance feedbackAsymptoticsIDecidableEq : DecidableEq I := Classical.decEq _
local instance feedbackAsymptoticsCoordinateDecidableEq : DecidableEq (Coordinate I Act) := Classical.decEq _

/-- The N=0 value is set to zero solely to define a sequence on all naturals.
Every positive N is the actual all-equilibrium radius supremum. -/
def feedbackRadius (V : StateSpace I Act → StateSpace I Act) (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act) (N : ℕ) : ℝ :=
  if hN : 0 < N then feedbackRadiusAt hN V ν η v else 0

def feedbackDiameter (V : StateSpace I Act → StateSpace I Act) (ν η : ℝ) (N : ℕ) : ℝ :=
  if hN : 0 < N then feedbackDiameterAt hN V ν η else 0

theorem feedbackRadius_eq {N : ℕ} (hN : 0 < N)
    (V : StateSpace I Act → StateSpace I Act) (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act) :
    feedbackRadius V ν η v N = feedbackRadiusAt hN V ν η v := dif_pos hN

theorem feedbackDiameter_eq {N : ℕ} (hN : 0 < N)
    (V : StateSpace I Act → StateSpace I Act) (ν η : ℝ) :
    feedbackDiameter V ν η N = feedbackDiameterAt hN V ν η := dif_pos hN

theorem feedbackRadius_nonneg (V : StateSpace I Act → StateSpace I Act) (hV : Continuous V)
    (ν η : ℝ) (v : ℝ → StateSpace I Act → StateSpace I Act) (N : ℕ) :
    0 ≤ feedbackRadius V ν η v N := by
  unfold feedbackRadius
  split_ifs with hN
  · exact feedbackRadiusAt_nonneg hN V hV ν η v
  · exact le_refl 0

theorem feedbackDiameter_nonneg (V : StateSpace I Act → StateSpace I Act) (hV : Continuous V)
    (ν η : ℝ) (N : ℕ) : 0 ≤ feedbackDiameter V ν η N := by
  unfold feedbackDiameter
  split_ifs with hN
  · exact feedbackDiameterAt_nonneg hN V hV ν η
  · exact le_refl 0

/-- Elementary squeeze step, separately identified as a rate-conditional
intermediate theorem. The actual analytic rate is supplied below. -/
theorem feedback_laws_tendsto_of_rate (V : StateSpace I Act → StateSpace I Act) (hV : Continuous V)
    (ν η : ℝ) (v : ℝ → StateSpace I Act → StateSpace I Act)
    {γ C C₀ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ (N : ℕ) (hN : 0 < N), (1/(N : ℝ))*C₀ ≤ 1/2 →
      feedbackRadiusAt hN V ν η v ≤ (C/2)*(1/(N : ℝ))^γ ∧
      feedbackDiameterAt hN V ν η ≤ C*(1/(N : ℝ))^γ) :
    Tendsto (feedbackRadius V ν η v) atTop (𝓝 0) ∧
    Tendsto (feedbackDiameter V ν η) atTop (𝓝 0) := by
  have he : ∀ᶠ N : ℕ in atTop,
      feedbackRadius V ν η v N ≤ (C/2)*(1/(N : ℝ))^γ ∧
      feedbackDiameter V ν η N ≤ C*(1/(N : ℝ))^γ := by
    filter_upwards [eventually_positive_small_grid C₀] with N hN
    rw [feedbackRadius_eq hN.1,feedbackDiameter_eq hN.1]
    exact hbound N hN.1 hN.2
  have hr : Tendsto (fun N : ℕ => (C/2)*(1/(N : ℝ))^γ) atTop (𝓝 0) := by
    simpa only [mul_zero] using (inverse_nat_power_tendsto_zero hγ).const_mul (C/2)
  have hd : Tendsto (fun N : ℕ => C*(1/(N : ℝ))^γ) atTop (𝓝 0) := by
    simpa only [mul_zero] using (inverse_nat_power_tendsto_zero hγ).const_mul C
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall (feedbackRadius_nonneg V hV ν η v)) (he.mono fun _ h => h.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall (feedbackDiameter_nonneg V hV ν η)) (he.mono fun _ h => h.2)⟩

/-- Fixed analytic data imply vanishing actual canonical radius and actual
 all-equilibrium diameter. No rate or convergence assumption is an input. -/
theorem actual_feedback_law_asymptotics
    [∀ i, Nonempty (Act i)] (V : StateSpace I Act → StateSpace I Act)
    (v vt : ℝ → StateSpace I Act → StateSpace I Act)
    {ν η β L Hs Ht Hd Hm HM : ℝ}
    (hν : 0 ≤ ν) (hη : 0 < η) (hβ : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht) (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hterminal : ∀ z, v 1 z = V z)
    (hgradient : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (v t) z‖ ≤ L)
    (hspace : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (v t))
    (hholder : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖fderiv ℝ (fderiv ℝ (v t)) y-fderiv ℝ (fderiv ℝ (v t)) z‖ ≤ Hs*‖y-z‖^β)
    (hderiv : ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun r => v r z) (vt t z) (Set.Icc (0 : ℝ) 1) t)
    (htHolder : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖vt s z-vt t z‖ ≤ Ht*|s-t|^(β/2))
    (hfirst : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (v s) z-fderiv ℝ (v t) z‖ ≤ Hd*|s-t|^(β/2))
    (hsecond : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (fderiv ℝ (v s)) z-fderiv ℝ (fderiv ℝ (v t)) z‖ ≤ Hm*|s-t|^(β/2))
    (hHessian : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (fderiv ℝ (v t)) z‖ ≤ HM)
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      vt t z+fderiv ℝ (v t) z (Analysis.feedbackDrift η (v t z))+
        (ν^2/2) • InnerProductSpace.laplacian (v t) z = 0) :
    Tendsto (feedbackRadius V ν η v) atTop (𝓝 0) ∧
    Tendsto (feedbackDiameter V ν η) atTop (𝓝 0) := by
  apply feedback_laws_tendsto_of_rate V (terminalMap_continuous V v hterminal hspace) ν η v
    (γ := β/2)
    (C := comparisonDiameterConstant (Fintype.card (Coordinate I Act)) (Fintype.card I)
      ν η β L Hs Ht Hd Hm HM)
    (C₀ := L*(1/(2*η))) (by positivity)
  intro N hN hsmall
  exact (actual_feedback_law_diameter_bound hN V v vt hν hη hβ.le hβ1 hL
    hHs hHt hHd hHm hHM hsmall hterminal hgradient hspace hholder hderiv htHolder
    hfirst hsecond hHessian hpde).2

/-- Choose N after the fixed analytic parameters. The returned strict
 canonical radius is exactly the input required by ActualCompletion; the
 realization and its limiting BNE-to-feedback implication remain separate. -/
theorem exists_noise_size_for_completion
    [∀ i, Nonempty (Act i)] (V : StateSpace I Act → StateSpace I Act)
    (v vt : ℝ → StateSpace I Act → StateSpace I Act)
    {ν η β L Hs Ht Hd Hm HM : ℝ}
    (hν : 0 ≤ ν) (hη : 0 < η) (hβ : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht) (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hterminal : ∀ z, v 1 z = V z)
    (hgradient : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (v t) z‖ ≤ L)
    (hspace : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (v t))
    (hholder : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖fderiv ℝ (fderiv ℝ (v t)) y-fderiv ℝ (fderiv ℝ (v t)) z‖ ≤ Hs*‖y-z‖^β)
    (hderiv : ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun r => v r z) (vt t z) (Set.Icc (0 : ℝ) 1) t)
    (htHolder : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖vt s z-vt t z‖ ≤ Ht*|s-t|^(β/2))
    (hfirst : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (v s) z-fderiv ℝ (v t) z‖ ≤ Hd*|s-t|^(β/2))
    (hsecond : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (fderiv ℝ (v s)) z-fderiv ℝ (fderiv ℝ (v t)) z‖ ≤ Hm*|s-t|^(β/2))
    (hHessian : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (fderiv ℝ (v t)) z‖ ≤ HM)
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      vt t z+fderiv ℝ (v t) z (Analysis.feedbackDrift η (v t z))+
        (ν^2/2) • InnerProductSpace.laplacian (v t) z = 0)
    (ρ : ℝ) (hρ : 0 < ρ) (Nmin : ℕ) :
    ∃ N : ℕ, Nmin ≤ N ∧ ∃ hN : 0 < N,
      (1/(N : ℝ))*(L*(1/(2*η))) ≤ 1/2 ∧
      IsProbability (canonicalLaw N ν η v) ∧
      Nonempty (FeedbackCandidates N V ν η) ∧
      feedbackRadiusAt hN V ν η v < ρ/8 ∧
      (∀ x : Strategy I Act N, IsFeedbackEquilibrium V ν η x →
        tv (outcomeLaw hN x) (canonicalLaw N ν η v) < ρ/8) ∧
      feedbackDiameterAt hN V ν η < ρ := by
  have hlim := actual_feedback_law_asymptotics V v vt hν hη hβ hβ1 hL
    hHs hHt hHd hHm hHM hterminal hgradient hspace hholder hderiv htHolder
    hfirst hsecond hHessian hpde
  have he : ∀ᶠ N : ℕ in atTop, Nmin ≤ N ∧ 0 < N ∧
      (1/(N : ℝ))*(L*(1/(2*η))) ≤ 1/2 ∧
      feedbackRadius V ν η v N < ρ/8 ∧ feedbackDiameter V ν η N < ρ := by
    filter_upwards [eventually_ge_atTop Nmin,eventually_positive_small_grid (L*(1/(2*η))),
      hlim.1.eventually_lt_const (by positivity : (0 : ℝ) < ρ/8),
      hlim.2.eventually_lt_const hρ] with N hmin hN hr hd
    exact ⟨hmin,hN.1,hN.2,hr,hd⟩
  obtain ⟨N,hmin,hN,hsmall,hr,hd⟩ := he.exists
  rw [feedbackRadius_eq hN] at hr
  rw [feedbackDiameter_eq hN] at hd
  refine ⟨N,hmin,hN,hsmall,canonicalLaw_probability hN ν η v,
    feedbackCandidates_nonempty hN V (terminalMap_continuous V v hterminal hspace) ν η,
    hr,?_,hd⟩
  intro x hx
  exact (outcomeLaw_le_feedbackRadiusAt hN V ν η v x hx).trans_lt hr

end KM.ConditionalComparison
