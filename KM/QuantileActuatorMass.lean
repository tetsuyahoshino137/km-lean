import KM.QuantileActuatorConstruction
import KM.QuantileActuatorMassAlgebra

noncomputable section
set_option maxHeartbeats 1500000
namespace KM.QuantileActuator
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance quantileActualMassIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileActualMassPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {K : ℕ}
  (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R)) (Q : ℕ)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ : ℝ) (hρ : 0 < ρ)


def baseCount (O A : I → Type) [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
    (R : I) {K : ℕ} (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R)) (Q : ℕ) : ℕ :=
  ProbeNetwork.auxiliaryCount O A R Q (Fintype.card (Circuit.pack e).Node)

def auxiliaryCount (O A : I → Type) [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
    (R : I) {K : ℕ} (e : Fin K → Circuit.Expr (ProbeNetwork.Coordinate O A R)) (Q Θ : ℕ) : ℕ :=
  baseCount O A R e Q+1+QuantileExtension.auxiliaryCount R Θ K

include hρ in
theorem baseWeight_eq : baseWeight O A R e Q ρ=QuantileActuatorMass.baseNormalizer (baseCount O A R e Q) ρ := by
  unfold baseWeight
  rw [ProbeNetwork.fullNormalizer_eq hρ]
  simp only [QuantileActuatorMass.baseNormalizer,baseCount,Nat.cast_add,Nat.cast_one]
  ring

variable (g : BaseGame I A) {Θ : ℕ}
  (profiles : Fin (K+1) → (h : QuantileExtension.Opponent R) → A h.val)
  (varpi : ℝ) (hv : 0 < varpi) (hΘ : 0 < Θ)

def fullWeight : ℝ := baseWeight O A R e Q ρ *
  QuantileExtension.normalizer R Θ K (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ)

include hΘ hρ in
theorem extensionWeight_eq :
    QuantileExtension.normalizer R Θ K (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) =
      QuantileActuatorMass.extensionNormalizer (baseCount O A R e Q) (QuantileExtension.auxiliaryCount R Θ K) ρ varpi := by
  rw [QuantileExtension.normalizer_eq R _ _ hΘ,baseWeight_eq R e Q ρ hρ]
  rfl

include hΘ hρ in
theorem fullWeight_eq : fullWeight R e Q ρ varpi (Θ := Θ) =
    1+(auxiliaryCount O A R e Q Θ : ℝ)*ρ+varpi := by
  unfold fullWeight
  rw [extensionWeight_eq R e Q ρ hρ varpi hΘ,baseWeight_eq R e Q ρ hρ,
    QuantileActuatorMass.normalizers_mul _ _ hρ]
  rfl

include hρ hv hΘ in
theorem fullWeight_pos : 0 < fullWeight R e Q ρ varpi (Θ := Θ) := by
  unfold fullWeight
  exact mul_pos (baseWeight_pos O A R e Q hρ)
    (QuantileExtension.normalizer_pos R _ _ (div_pos hρ (baseWeight_pos O A R e Q hρ))
      (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ)

abbrev outputState (m : Fin Θ) : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).State :=
  QuantileExtension.observation (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient)
    (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (QuantileExtension.outputState m)

theorem originalType_injective (i : I) : Function.Injective (originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ i) := by
  intro t u h
  have h₁ := congrArg Subtype.val (Sum.inl.inj h)
  have h₂ := congrArg Subtype.val (Sum.inl.inj h₁)
  exact Sum.inl.inj h₂

theorem game_finite : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).IsFinite := by
  intro i
  change Finite ((baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ).Types i ⊕ QuantileExtension.FreshTypes (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (Θ := Θ) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) i)
  infer_instance

theorem original_prior (t : ∀ i, O i) :
    (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior (fun i => originalType p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ i (t i)) = p t/fullWeight R e Q ρ varpi (Θ := Θ) := by
  rw [QuantileExtension.old_prior (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ hRC]
  have hs : (fun i => baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ i (t i)) = ProbeNetwork.seedState p hO R C hRC recipient (Circuit.pack e).outputIndex 0 (ProbeNetwork.compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ ρ hρ hρ (.inl t) := by
    funext i
    exact (ProbeNetwork.seed_original p hO R C hRC recipient (Circuit.pack e).outputIndex 0 (ProbeNetwork.compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ ρ hρ hρ t i).symm
  rw [hs,ProbeNetwork.prior_seed_atom p hO R C hRC recipient (Circuit.pack e).outputIndex 0 (ProbeNetwork.compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ ρ hρ hρ]
  exact div_div _ _ _

theorem output_prior (m : Fin Θ) :
    (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m) = (varpi/Θ)/fullWeight R e Q ρ varpi (Θ := Θ) := by
  rw [QuantileExtension.output_prior (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ hRC]
  unfold fullWeight
  simp only [div_div]
  congr 1
  ring

theorem output_mass : (∑ m : Fin Θ, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m)) =
    varpi/fullWeight R e Q ρ varpi (Θ := Θ) := by
  rw [QuantileExtension.output_mass (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ hRC]
  exact div_div _ _ _

theorem outputLaw_probability (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy) : IsProbability (outputLaw p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ) := by
  have hp := QuantileExtension.outputLaw_probability (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ σ
  convert hp using 1

theorem physical_output_measure (σ : (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).Strategy)
    (a : (h : QuantileExtension.Opponent R) → A h.val) :
    (∑ m : Fin Θ, (game p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ).prior (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m) *
      ∏ h : QuantileExtension.Opponent R, σ h.val (outputState p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ m h.val) (a h)) =
      (varpi/fullWeight R e Q ρ varpi (Θ := Θ))*outputLaw p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ g profiles varpi hv hΘ σ a := by
  rw [QuantileExtension.physical_output_measure (baseline p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) R C (baselineOriginal p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ R recipient) (sources p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) (originalSet p hO R C hRC recipient e Q Rhigh Rlow Chigh Clow fillerAction ρ hρ) g Rhigh Rlow Chigh fillerAction profiles (ρ/baseWeight O A R e Q ρ) (varpi/baseWeight O A R e Q ρ) (div_pos hρ (baseWeight_pos O A R e Q hρ)) (div_pos hv (baseWeight_pos O A R e Q hρ)) hΘ hRC]
  rw [div_div]
  rfl

#print axioms original_prior
#print axioms output_mass
#print axioms physical_output_measure
#print axioms fullWeight_eq
end KM.QuantileActuator
