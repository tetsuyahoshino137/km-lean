import KM.ParabolicTimeReversal
import KM.FeedbackAsymptotics

/-! Fixed forward analytic data, transported through the actual payoff
coordinate isometry, give all-noise-size feedback-law convergence and the
finite-size choice. Forward PDE existence/regularity remain explicit raw
inputs in these intermediate statements. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis.ParabolicTransport
open ConditionalComparison TimeAgentFeedback Filter Topology

variable {I : Type} [Fintype I] {Act : I → Type} [∀ i, Fintype (Act i)]
  [∀ i, Nonempty (Act i)]
local instance parabolicFeedbackIDecidableEq : DecidableEq I := Classical.decEq _
local instance parabolicFeedbackDecidableEq : DecidableEq (Coordinate I Act) := Classical.decEq _

/-- The same fixed forward map u and its reversed pullback are used for
all N. No noise size or convergence premise appears on the input side. -/
theorem forward_payoff_feedback_asymptotics
    (V : PayoffSpace I Act → PayoffSpace I Act)
    (u ut : ℝ → Space (Fintype.card (PayoffCoordinate I Act)) →
      Space (Fintype.card (PayoffCoordinate I Act)))
    {ν η β L Hs Ht Hd Hm HM : ℝ}
    (hν : 0 ≤ ν) (hη : 0 < η) (hβ : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht) (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hinitial : ∀ z, u 0 (payoffCoordinates z) = payoffCoordinates (V z))
    (hgradient : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (u t) z‖ ≤ L)
    (hspace : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (u t))
    (hholder : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖fderiv ℝ (fderiv ℝ (u t)) y-fderiv ℝ (fderiv ℝ (u t)) z‖ ≤ Hs*‖y-z‖^β)
    (hderiv : ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun r => u r z) (ut t z) (Set.Icc (0 : ℝ) 1) t)
    (htHolder : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖ut s z-ut t z‖ ≤ Ht*|s-t|^(β/2))
    (hfirst : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (u s) z-fderiv ℝ (u t) z‖ ≤ Hd*|s-t|^(β/2))
    (hsecond : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (fderiv ℝ (u s)) z-fderiv ℝ (fderiv ℝ (u t)) z‖ ≤ Hm*|s-t|^(β/2))
    (hHessian : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (fderiv ℝ (u t)) z‖ ≤ HM)
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ut t z = fderiv ℝ (u t) z
        (conjugateMap (payoffCoordinates (I := I) (A := Act)) (feedbackDrift η) (u t z))+
        (ν^2/2) • InnerProductSpace.laplacian (u t) z) :
    Tendsto (feedbackRadius V ν η (backward payoffCoordinates u)) atTop (𝓝 0) ∧
    Tendsto (feedbackDiameter V ν η) atTop (𝓝 0) := by
  let e := payoffCoordinates (I := I) (A := Act)
  have hterminal' := backward_terminal e u V hinitial
  have hgradient' := backward_gradient_bound e u hgradient
  have hspace' := backward_contDiff e u hspace
  have hholder' := backward_hessian_holder e u hholder
  have hderiv' := backward_hasDerivWithinAt e u ut hderiv
  have htHolder' := backward_timeDerivative_holder e ut htHolder
  have hfirst' := backward_gradient_time_holder e u hfirst
  have hsecond' := backward_hessian_time_holder e u hsecond
  have hHessian' := backward_hessian_bound e u hHessian
  have hpde' := backward_pde e u ut (feedbackDrift η) ν hpde
  exact actual_feedback_law_asymptotics V
    (backward e u) (backwardTimeDerivative e ut)
    hν hη hβ hβ1 hL hHs hHt hHd hHm hHM
    hterminal' hgradient' hspace' hholder' hderiv' htHolder' hfirst' hsecond' hHessian' hpde'


/-- Exact interface for choosing N after ν, η, V, and the forward solution
and all its bounds. Realization and its BNE limit property are separate. -/
theorem forward_payoff_exists_noise_size
    (V : PayoffSpace I Act → PayoffSpace I Act)
    (u ut : ℝ → Space (Fintype.card (PayoffCoordinate I Act)) →
      Space (Fintype.card (PayoffCoordinate I Act)))
    {ν η β L Hs Ht Hd Hm HM : ℝ}
    (hν : 0 ≤ ν) (hη : 0 < η) (hβ : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht) (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hinitial : ∀ z, u 0 (payoffCoordinates z) = payoffCoordinates (V z))
    (hgradient : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (u t) z‖ ≤ L)
    (hspace : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (u t))
    (hholder : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖fderiv ℝ (fderiv ℝ (u t)) y-fderiv ℝ (fderiv ℝ (u t)) z‖ ≤ Hs*‖y-z‖^β)
    (hderiv : ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun r => u r z) (ut t z) (Set.Icc (0 : ℝ) 1) t)
    (htHolder : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖ut s z-ut t z‖ ≤ Ht*|s-t|^(β/2))
    (hfirst : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (u s) z-fderiv ℝ (u t) z‖ ≤ Hd*|s-t|^(β/2))
    (hsecond : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (fderiv ℝ (u s)) z-fderiv ℝ (fderiv ℝ (u t)) z‖ ≤ Hm*|s-t|^(β/2))
    (hHessian : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (fderiv ℝ (u t)) z‖ ≤ HM)
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ut t z = fderiv ℝ (u t) z
        (conjugateMap (payoffCoordinates (I := I) (A := Act)) (feedbackDrift η) (u t z))+
        (ν^2/2) • InnerProductSpace.laplacian (u t) z)
    (ρ : ℝ) (hρ : 0 < ρ) (Nmin : ℕ) :
    ∃ N : ℕ, Nmin ≤ N ∧ ∃ hN : 0 < N,
      (1/(N : ℝ))*(L*(1/(2*η))) ≤ 1/2 ∧
      IsProbability (canonicalLaw N ν η (backward payoffCoordinates u)) ∧
      Nonempty (FeedbackCandidates N V ν η) ∧
      feedbackRadiusAt hN V ν η (backward payoffCoordinates u) < ρ/8 ∧
      (∀ x : Strategy I Act N, IsFeedbackEquilibrium V ν η x →
        tv (outcomeLaw hN x) (canonicalLaw N ν η (backward payoffCoordinates u)) < ρ/8) ∧
      feedbackDiameterAt hN V ν η < ρ := by
  let e := payoffCoordinates (I := I) (A := Act)
  have hterminal' := backward_terminal e u V hinitial
  have hgradient' := backward_gradient_bound e u hgradient
  have hspace' := backward_contDiff e u hspace
  have hholder' := backward_hessian_holder e u hholder
  have hderiv' := backward_hasDerivWithinAt e u ut hderiv
  have htHolder' := backward_timeDerivative_holder e ut htHolder
  have hfirst' := backward_gradient_time_holder e u hfirst
  have hsecond' := backward_hessian_time_holder e u hsecond
  have hHessian' := backward_hessian_bound e u hHessian
  have hpde' := backward_pde e u ut (feedbackDrift η) ν hpde
  exact exists_noise_size_for_completion V
    (backward e u) (backwardTimeDerivative e ut)
    hν hη hβ hβ1 hL hHs hHt hHd hHm hHM
    hterminal' hgradient' hspace' hholder' hderiv' htHolder' hfirst' hsecond' hHessian' hpde' ρ hρ Nmin


end KM.Analysis.ParabolicTransport
