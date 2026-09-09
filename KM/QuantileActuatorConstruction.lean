import KM.QuantileExtensionEquilibrium
import KM.QuantileExtensionMass
import KM.ProbeForestRealization
import KM.QuantileTargetCircuits
import KM.JointQuantileTV

/-! A single actual game containing own-input probes, every CDF circuit,
all comparison flags, and all correlated-output recipients. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace KM.QuantileActuator
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance quantileActuatorIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileActuatorPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {K : ℕ}
  (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R)) (Q : ℕ)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ : ℝ) (hρ : 0 < ρ)

abbrev baseline : Elaboration I A := ProbeNetwork.game p hO R C hRC recipient (Circuit.pack e).outputIndex 0 (ProbeNetwork.compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ ρ hρ hρ
instance baseline_types_fintype (i : I) : Fintype ((baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ).Types i) :=
  inferInstanceAs (Fintype ((ProbeNetwork.baseline p hO R C hRC recipient (Circuit.pack e).outputIndex 0 (ProbeNetwork.compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ ρ hρ hρ).Types i))

abbrev baselineOriginal (i : I) (t : O i) : (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ).Types i :=
  ProbeNetwork.originalType p hO R C hRC recipient (Circuit.pack e).outputIndex 0 (ProbeNetwork.compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ ρ hρ hρ i t
abbrev sources (l : Fin K) : (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ).Types C :=
  ProbeNetwork.nodeType p hO R C hRC recipient (Circuit.pack e).outputIndex 0 (ProbeNetwork.compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ ρ hρ hρ (Circuit.packedIndex e l)
def originalSet (i : I) : Set ((baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ).Types i) :=
  Set.range (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ i)

def baseWeight (O A : I → Type) [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
    (R : I) {K : ℕ} (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R)) (Q : ℕ) (ρ : ℝ) : ℝ :=
  ProbeNetwork.fullNormalizer O A R Q (Fintype.card (Circuit.pack e).Node) ρ ρ

theorem baseWeight_pos (O A : I → Type) [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
    (R : I) {K : ℕ} (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R)) (Q : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < baseWeight O A R e Q ρ := ProbeNetwork.fullNormalizer_pos hρ hρ

theorem baseline_original_zero (i : I) (ti : (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ).Types i)
    (hti : ti ∈ originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ i) : (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ).IsNormal 0 i ti := by
  obtain ⟨t,rfl⟩ := hti
  exact ProbeNetwork.original_normal p hO R C hRC recipient (Circuit.pack e).outputIndex 0 (ProbeNetwork.compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ ρ hρ hρ i t

variable (g : BaseGame I A) {Θ : ℕ}
  (profiles : Fin (K+1) → (h : QuantileExtension.Opponent R) → A h.val)
  (varpi : ℝ) (hv : 0 < varpi) (hΘ : 0 < Θ)

abbrev game : Elaboration I A := QuantileExtension.game (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ
abbrev originalType (i : I) (t : O i) : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Types i :=
  Sum.inl (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ i t)
abbrev restriction (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy) : (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ).Strategy :=
  QuantileExtension.restriction (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ σ
abbrev originalPoint (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy) : ProbeNetwork.strategyDomain O A R :=
  ProbeNetwork.originalPoint p hO R C hRC recipient (Circuit.pack e).outputIndex 0 (ProbeNetwork.compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ ρ hρ hρ (restriction p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ)
abbrev outputLaw (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy) : ((h : QuantileExtension.Opponent R) → A h.val) → ℝ :=
  QuantileExtension.outputLaw (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ σ

theorem original_normal (i : I) (t : O i) :
    (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).IsNormal g i (originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ i t) :=
  QuantileExtension.original_normal (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ hRC i (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ i t) ⟨t,rfl⟩

theorem restriction_bne (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy) (hσ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).IsBNE σ) :
    (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ).IsBNE (restriction p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ) :=
  QuantileExtension.restriction_bne (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ hRC (baseline_original_zero p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) σ hσ

theorem bne_exists : ∃ σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).IsBNE σ :=
  QuantileExtension.game_bne_exists (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ

#print axioms restriction_bne
#print axioms original_normal
end KM.QuantileActuator
