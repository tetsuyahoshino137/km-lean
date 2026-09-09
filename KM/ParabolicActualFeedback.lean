import KM.ParabolicActualData

/-! Actual classical existence discharges every PDE/regularity input in the
feedback-law asymptotics for a fixed smooth compact payoff cutoff. Finite
game realization and limiting BNE implementation remain separate. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
namespace KM.Analysis.ParabolicTransport
open ConditionalComparison TimeAgentFeedback Filter Topology
open scoped BoundedContinuousFunction NNReal ContDiff

variable {I : Type} [Fintype I] {Act : I → Type} [∀ i, Fintype (Act i)]
  [∀ i, Nonempty (Act i)]
local instance parabolicActualFeedbackIDecidableEq : DecidableEq I := Classical.decEq _
local instance parabolicActualFeedbackCoordinateDecidableEq :
    DecidableEq (Coordinate I Act) := Classical.decEq _

def payoffCoordinateDrift (η : ℝ) (hη : 0 < η) :
    Space (Fintype.card (PayoffCoordinate I Act)) →ᵇ
      Space (Fintype.card (PayoffCoordinate I Act)) :=
  (payoffCoordinates (I := I) (A := Act)).toLinearIsometry.toContinuousLinearMap.compLeftContinuousBounded _
    ((feedbackDriftBCF (I := I) (A := Act) η hη).compContinuous
      ⟨payoffCoordinates.symm,payoffCoordinates.symm.continuous⟩)

theorem payoffCoordinateDrift_coe (η : ℝ) (hη : 0 < η) :
    ⇑(payoffCoordinateDrift (I := I) (Act := Act) η hη) =
      conjugateMap payoffCoordinates (feedbackDrift η) := rfl

theorem payoffCoordinateDrift_lipschitz {η : ℝ} (hη : 0 < η) :
    LipschitzWith ⟨1/(2*η),by positivity⟩ (payoffCoordinateDrift (I := I) (Act := Act) η hη) :=
  by
    rw [payoffCoordinateDrift_coe]
    have hbase := feedbackDrift_lipschitz (I := I) (A := Act) hη
    exact conjugateMap_lipschitz (payoffCoordinates (I := I) (A := Act)) hbase

/-- Fixed ν,η,V give a single actual comparison family for every N.
No PDE solution, regularity certificate, rate, or equilibrium-diameter
bound is a hypothesis. The smooth compact cutoff is precisely the class
constructed earlier from the original finite game. -/
theorem smooth_payoff_feedback_concentration
    (V : PayoffSpace I Act → PayoffSpace I Act)
    (hV : ContDiff ℝ ∞ V) (hsupport : HasCompactSupport V)
    (ν : ℝ≥0) (hν : 0 < ν) (η : ℝ) (hη : 0 < η) :
    ∃ v : ℝ → PayoffSpace I Act → PayoffSpace I Act, ∃ C : ℝ, 0 ≤ C ∧
      (∀ z, v 1 z = V z) ∧
      Tendsto (feedbackRadius V (ν : ℝ) η v) atTop (𝓝 0) ∧
      Tendsto (feedbackDiameter V (ν : ℝ) η) atTop (𝓝 0) ∧
      ∀ ρ : ℝ, 0 < ρ → ∀ Nmin : ℕ,
        ∃ N : ℕ, Nmin ≤ N ∧ ∃ hN : 0 < N,
          (1/(N : ℝ))*(C*(1/(2*η))) ≤ 1/2 ∧
          IsProbability (canonicalLaw N (ν : ℝ) η v) ∧
          Nonempty (FeedbackCandidates N V (ν : ℝ) η) ∧
          feedbackRadiusAt hN V (ν : ℝ) η v < ρ/8 ∧
          (∀ x : Strategy I Act N, IsFeedbackEquilibrium V (ν : ℝ) η x →
            tv (outcomeLaw hN x) (canonicalLaw N (ν : ℝ) η v) < ρ/8) ∧
          feedbackDiameterAt hN V (ν : ℝ) η < ρ := by
  let d := Fintype.card (PayoffCoordinate I Act)
  let e := payoffCoordinates (I := I) (A := Act)
  let f := payoffCoordinateDrift (I := I) (Act := Act) η hη
  have hLip := payoffCoordinateDrift_lipschitz (I := I) (Act := Act) hη
  let W := conjugateMap e V
  have hW : ContDiff ℝ ∞ W := conjugateMap_smooth e hV
  have hWs : HasCompactSupport W := conjugateMap_compactSupport e hsupport
  let u₀ := smoothCompactC1 W hW hWs
  obtain ⟨u,hu,hi,hspace,hclassical,hbounds,hunique⟩ :=
    exists_global_classical_mildSolution d ν hν f hLip u₀ hW hWs
  obtain ⟨C,hC,hB⟩ := hbounds (1/2) (by norm_num) (by norm_num)
  obtain ⟨hg,hh,ht,hf,hs,hM⟩ := forwardValue_bounds d ν f u hB
  let U := forwardValue d u
  let Ut := forwardTime d ν f u
  have hU₀ : ∀ z, U 0 (e z) = e (V z) := by
    intro z
    change forwardValue d u 0 (e z) = e (V z)
    rw [forwardValue_initial d u u₀ hi]
    change e (V (e.symm (e z))) = e (V z)
    rw [e.symm_apply_apply]
  have hUspace := forwardValue_contDiff d u hspace
  have hUt := forwardValue_hasDerivWithinAt d ν f u hclassical
  have hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      Ut t z = fderiv ℝ (U t) z (conjugateMap e (feedbackDrift η) (U t z))+
        ((ν : ℝ)^2/2) • InnerProductSpace.laplacian (U t) z := by
    intro t _ z
    exact forwardTime_pde d ν f u t z
  have hconv := forward_payoff_feedback_asymptotics V U Ut ν.coe_nonneg hη
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)
    hC hC hC hC hC hC hU₀ hg hUspace hh hUt ht hf hs hM hpde
  refine ⟨backward e U,C,hC,backward_terminal e U V hU₀,hconv.1,hconv.2,?_⟩
  intro ρ hρ Nmin
  exact forward_payoff_exists_noise_size V U Ut ν.coe_nonneg hη
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)
    hC hC hC hC hC hC hU₀ hg hUspace hh hUt ht hf hs hM hpde ρ hρ Nmin

end KM.Analysis.ParabolicTransport
