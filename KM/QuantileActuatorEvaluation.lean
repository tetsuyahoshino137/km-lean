import KM.QuantileActuatorConstruction

noncomputable section
set_option maxHeartbeats 500000
namespace KM.QuantileActuator
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance quantileEvaluationIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileEvaluationPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {K : ℕ}
  (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R)) (Q : ℕ)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ : ℝ) (hρ : 0 < ρ)

variable (g : BaseGame I A) {Θ : ℕ}
  (profiles : Fin (K+1) → (h : QuantileExtension.Opponent R) → A h.val)
  (varpi : ℝ) (hv : 0 < varpi) (hΘ : 0 < Θ)

theorem every_bne_cdf (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow) (hQ : 0 < Q)
    (target : C(ProbeNetwork.strategyDomain O A R, Fin (K+1) → ℝ))
    (hebound : ∀ l y, 0 ≤ (e l).eval y ∧ (e l).eval y ≤ 1)
    {γ : ℝ} (heapprox : ∀ l (x : ProbeNetwork.strategyDomain O A R) y,
      ‖y-x.val‖ ≤ 1/(Q : ℝ) → |(e l).eval y-OutputLabels.cumulative (target x) (l.val+1)| < γ)
    (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy) (hσ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).IsBNE σ) (l : Fin K) :
    |σ C (.inl (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ l)) Chigh-
      OutputLabels.cumulative (target (originalPoint p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ)) (l.val+1)| < γ := by
  have hb := restriction_bne p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ hσ
  have he := ProbeNetwork.every_bne_packed_output p hO R C hRC Chigh Q recipient 0 e Rhigh Rlow Clow fillerAction ρ ρ hρ hρ hR hC (restriction p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ) hb l
  change (restriction p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ) C (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ l) Chigh = _ at he
  change |(restriction p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ) C (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ l) Chigh - _| < γ
  rw [he, Circuit.clip01_fixed (hebound l _)]
  exact heapprox l (originalPoint p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ) _
    (ProbeNetwork.every_bne_read_error p hO R C hRC recipient (Circuit.pack e).outputIndex 0 (ProbeNetwork.compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ ρ hρ hρ hC hQ (restriction p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ) hb)

local instance quantileEvaluationOpponentDecidableEq : DecidableEq (QuantileExtension.Opponent R) := fun a b => Classical.propDecidable (a=b)
variable (c : Fin (K+1) ≃ ((h : QuantileExtension.Opponent R) → A h.val))

def targetCoordinates
    (target : C(ProbeNetwork.strategyDomain O A R, ((h : QuantileExtension.Opponent R) → A h.val) → ℝ)) :
    C(ProbeNetwork.strategyDomain O A R, Fin (K+1) → ℝ) :=
  ⟨fun x => target x ∘ c, continuous_pi (fun l => (continuous_apply (c l)).comp target.continuous)⟩

theorem targetCoordinates_probability
    (target : C(ProbeNetwork.strategyDomain O A R, ((h : QuantileExtension.Opponent R) → A h.val) → ℝ))
    (htarget : ∀ x, IsProbability (target x)) (x : ProbeNetwork.strategyDomain O A R) :
    IsProbability (targetCoordinates R c target x) := by
  refine ⟨fun l => (htarget x).1 (c l),?_⟩
  exact (c.sum_comp (target x)).trans (htarget x).2

/-- The physical common-label output of this one actual game approximates
an arbitrary correlated joint target, at every BNE of this game. -/
theorem every_bne_joint_tv (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow) (hQ : 0 < Q)
    (target : C(ProbeNetwork.strategyDomain O A R, ((h : QuantileExtension.Opponent R) → A h.val) → ℝ))
    (htarget : ∀ x, IsProbability (target x))
    (hebound : ∀ l y, 0 ≤ (e l).eval y ∧ (e l).eval y ≤ 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (heapprox : ∀ l (x : ProbeNetwork.strategyDomain O A R) y,
      ‖y-x.val‖ ≤ 1/(Q : ℝ) → |(e l).eval y-OutputLabels.cumulative (target x ∘ c) (l.val+1)| < γ)
    (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ).Strategy) (hσ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ).IsBNE σ) :
    tv (outputLaw p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ σ) (target (originalPoint p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ σ)) ≤ 2*(K : ℝ)*γ+3*(K : ℝ)/Θ := by
  have happrox := every_bne_cdf p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ hR hC hQ (targetCoordinates R c target) hebound heapprox σ hσ
  have ht := OutputLabels.joint_quantile_tv_bound c (target (originalPoint p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g c varpi hv hΘ σ))
    (htarget _) hΘ hγ (fun l => σ C (.inl (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ l)) Chigh)
    (fun m l => σ R (QuantileExtension.flagType (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C
      (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) m l) Rhigh)
    (fun m h a => σ h.val (QuantileExtension.finalType (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C
      (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) m h) a)
    (fun m h => ⟨(σ h.val _).nonneg, (σ h.val _).finite_total⟩)
    (fun l => (happrox l).le)
    (QuantileExtension.flag_binary (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction c (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ hRC hR σ hσ)
    (QuantileExtension.final_best_response (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction c (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ hRC σ hσ)
  convert ht using 1

#print axioms every_bne_cdf
#print axioms every_bne_joint_tv
end KM.QuantileActuator
