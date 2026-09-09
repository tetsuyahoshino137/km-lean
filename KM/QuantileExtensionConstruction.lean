import KM.QuantileExtensionLayout
import KM.NormalFiniteExtension
import KM.QuantileLabels

/-! One actual extension contains all flags, all opponent final types, and
common-label output states. Old helpers are passive in every added state. -/
noncomputable section
namespace KM.QuantileExtension
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  (E : Elaboration I A) [∀ i, Fintype (E.Types i)]
local instance quantileConstructionIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance quantileConstructionPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (R C : I) (recipient : E.Types R) {Θ K : ℕ} (source : Fin K → E.Types C)

abbrev FreshTypes (i : I) : Type :=
  TrimFreshTypes.Fresh E (rawObserve E R C recipient (Θ := Θ) source) i
abbrev observation : Extra R Θ K → ∀ i, E.Types i ⊕ FreshTypes E R C recipient (Θ := Θ) source i :=
  TrimFreshTypes.observe E (rawObserve E R C recipient source)
instance fresh_types_fintype (i : I) : Fintype (FreshTypes E R C recipient (Θ := Θ) source i) :=
  TrimFreshTypes.freshFintype _ _ _

def flagType (m : Fin Θ) (l : Fin K) : E.Types R ⊕ FreshTypes E R C recipient (Θ := Θ) source R :=
  .inr ⟨flagTag m l, flagState m l, flag_R E R C recipient source m l⟩
def finalType (m : Fin Θ) (h : Opponent R) : E.Types h.val ⊕ FreshTypes E R C recipient (Θ := Θ) source h.val :=
  .inr ⟨finalTag m, outputState m, output_opponent E R C recipient source m h⟩

@[simp] theorem observation_flag_R (m : Fin Θ) (l : Fin K) :
    observation E R C recipient source (flagState m l) R=flagType E R C recipient source m l :=
  TrimFreshTypes.observe_new _ _ _ _ _ (flag_R E R C recipient source m l)

@[simp] theorem observation_flag_C (hRC : R ≠ C) (m : Fin Θ) (l : Fin K) :
    observation E R C recipient source (flagState m l) C=.inl (source l) :=
  TrimFreshTypes.observe_old _ _ _ _ _ (flag_C E R C recipient source hRC m l)

@[simp] theorem observation_score_R (m : Fin Θ) (l : Fin K) (h : Opponent R) :
    observation E R C recipient source (scoreState m l h) R=flagType E R C recipient source m l :=
  TrimFreshTypes.observe_new _ _ _ _ _ (score_R E R C recipient source m l h)

@[simp] theorem observation_score_owner (m : Fin Θ) (l : Fin K) (h : Opponent R) :
    observation E R C recipient source (scoreState m l h) h.val=finalType E R C recipient source m h :=
  TrimFreshTypes.observe_new _ _ _ _ _ (score_owner E R C recipient source m l h)

@[simp] theorem observation_constant_owner (m : Fin Θ) (h : Opponent R) :
    observation E R C recipient source (constantState m h) h.val=finalType E R C recipient source m h :=
  TrimFreshTypes.observe_new _ _ _ _ _ (constant_owner E R C recipient source m h)

@[simp] theorem observation_output_R (m : Fin Θ) :
    observation E R C recipient source (outputState m) R=.inl recipient :=
  TrimFreshTypes.observe_old _ _ _ _ _ (output_R E R C recipient source m)

@[simp] theorem observation_output_opponent (m : Fin Θ) (h : Opponent R) :
    observation E R C recipient source (outputState m) h.val=finalType E R C recipient source m h :=
  TrimFreshTypes.observe_new _ _ _ _ _ (output_opponent E R C recipient source m h)

def weight (r v : ℝ) : Extra R Θ K → ℝ
  | .inr (.inr (.inr _)) => v/Θ
  | _ => r

theorem weight_pos {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (hΘ : 0 < Θ) :
    ∀ x : Extra R Θ K, 0 < weight R r v x := by
  rintro (⟨m,l⟩ | (⟨m,l,j⟩ | (⟨m,j⟩ | m)))
  · exact hr
  · exact hr
  · exact hr
  · exact div_pos hv (Nat.cast_pos.mpr hΘ)

variable (S : (i : I) → Set (E.Types i)) (g : BaseGame I A)
  (Rhigh Rlow : A R) (Chigh : A C) (fillerAction : ∀ i, A i)
  (profiles : Fin (K+1) → (h : Opponent R) → A h.val) (r v : ℝ)

def helperPayoff (i : I) (a : ActionProfile I A) : Extra R Θ K → ℝ
  | .inl (m,l) => if i=R then
      GateExtension.helperPayoff Rhigh Rlow
        (((if a C=Chigh then 1 else 0)-OutputLabels.midpoint Θ m.val)/r) (a R)
      else if i=C then 0 else if a i=fillerAction i then 1 else 0
  | .inr (.inl (m,l,h)) => if i=h.val then
      (if a R=Rhigh then 1 else 0)*
        ((if a h.val=profiles l.castSucc h then 1 else 0)-
          (if a h.val=profiles l.succ h then 1 else 0))/r
      else if i=R then 0 else if a i=fillerAction i then 1 else 0
  | .inr (.inr (.inl (m,h))) => if i=h.val then
      (if a h.val=profiles (Fin.last K) h then 1 else 0)/r
      else if a i=fillerAction i then 1 else 0
  | .inr (.inr (.inr _)) => 0

variable (hr : 0 < r) (hv : 0 < v) (hΘ : 0 < Θ)

def game : Elaboration I A :=
  FiniteExtension.game E (observation E R C recipient source)
    (TrimFreshTypes.reachable E (rawObserve E R C recipient source))
    (weight R r v) (weight_pos R hr hv hΘ)
    (FiniteExtension.normalPayoff E (observation E R C recipient source) S g
      (helperPayoff R C Rhigh Rlow Chigh fillerAction profiles r))

instance game_types_fintype (i : I) :
    Fintype ((game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Types i) :=
  inferInstanceAs (Fintype (E.Types i ⊕ FreshTypes E R C recipient (Θ := Θ) source i))

def restriction (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy) : E.Strategy :=
  fun i ti => σ i (.inl ti)

theorem game_bne_exists :
    ∃ σ, (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).IsBNE σ := by
  letI : ∀ i, Nonempty (A i) := fun i => ⟨fillerAction i⟩
  exact FiniteExtension.game_bne_exists _ _ _ _ _ _

theorem original_normal (hRC : R ≠ C) (i : I) (ti : E.Types i) (hti : ti ∈ S i) :
    (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).IsNormal g i (.inl ti) :=
  FiniteExtension.normal_game_original _ _ _ _ _ _ _ _
    (TrimFreshTypes.observe_injective _ _ (rawObserve_injective E R C recipient source hRC))
    (TrimFreshTypes.fresh_at_each_atom _ _ (fresh_at_each_atom E R C recipient source hRC)) i ti hti

theorem restriction_bne (hRC : R ≠ C) (hzero : ∀ i ti, ti ∈ S i → E.IsNormal 0 i ti)
    (σ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).Strategy)
    (hσ : (game E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ).IsBNE σ) :
    E.IsBNE (restriction E R C recipient source S g Rhigh Rlow Chigh fillerAction profiles r v hr hv hΘ σ) :=
  FiniteExtension.normal_game_restrict_bne _ _ _ _ _ _ _ _
    (TrimFreshTypes.observe_injective _ _ (rawObserve_injective E R C recipient source hRC))
    (TrimFreshTypes.fresh_at_each_atom _ _ (fresh_at_each_atom E R C recipient source hRC)) hzero σ hσ

#print axioms restriction_bne
#print axioms original_normal
end KM.QuantileExtension
