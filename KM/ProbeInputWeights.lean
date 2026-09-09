import KM.CircuitManyInputs
import KM.ProbeNetworkInterfaces

/-! Concrete linear read weights for every original coordinate: direct reads
for other players, and the average of Q probes for the controller itself. -/
noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeWeightIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeWeightPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Coordinate (O A : I → Type) (R : I) : Type :=
  (O R × A R) ⊕ ((s : ManyGateNetwork.Source O R) × A s.1)

abbrev Port (O A : I → Type) (R : I) (Q : ℕ) : Type :=
  (s : ManyGateNetwork.Source (InputTypes O A R Q) R) × A s.1

def directPort (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
    (R : I) {Q : ℕ} (s : ManyGateNetwork.Source O R) (b : A s.1) : Port O A R Q :=
  ⟨⟨s.1, ProbeSeed.originalType p hO R s.1 s.2⟩, b⟩

def ownPort (R C : I) (hRC : R ≠ C) (Chigh : A C) {Q : ℕ}
    (t : O R) (b : A R) (n : Fin Q) : Port O A R Q :=
  ⟨⟨⟨C, Ne.symm hRC⟩, ProbeSeed.auxiliaryType R C (Ne.symm hRC) (t,b,n)⟩, Chigh⟩

def portDelta {R : I} {Q : ℕ} (u v : Port O A R Q) : ℝ := if v=u then 1 else 0

theorem portDelta_sum {R : I} {Q : ℕ} (u : Port O A R Q)
    (x : (s : ManyGateNetwork.Source (InputTypes O A R Q) R) → A s.1 → ℝ) :
    (∑ s, ∑ b, portDelta u ⟨s,b⟩ * x s b) = x u.1 u.2 := by
  classical
  have h : (∑ v : Port O A R Q, portDelta u v * x v.1 v.2) = x u.1 u.2 := by
    calc
      _ = portDelta u u * x u.1 u.2 := by
        apply Finset.sum_eq_single u
        · intro v _ hv
          simp only [portDelta, if_neg hv, zero_mul]
        · simp
      _ = _ := by simp [portDelta]
  simpa only [Fintype.sum_sigma] using h

def readWeights (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
    (R C : I) (hRC : R ≠ C) (Chigh : A C) (Q : ℕ) :
    Coordinate O A R → (s : ManyGateNetwork.Source (InputTypes O A R Q) R) → A s.1 → ℝ
  | .inl ⟨t,b⟩, s, a => (∑ n : Fin Q, portDelta (ownPort R C hRC Chigh t b n) ⟨s,a⟩)/Q
  | .inr ⟨t,b⟩, s, a => portDelta (directPort p hO R t b) ⟨s,a⟩

theorem inputTransform_direct (p : DiscreteProb (∀ i, O i))
    (hO : ManyGateNetwork.PositiveOriginalMarginals p) (R C : I) (hRC : R ≠ C)
    (Chigh : A C) (Q : ℕ)
    (x : (s : ManyGateNetwork.Source (InputTypes O A R Q) R) → A s.1 → ℝ)
    (s : ManyGateNetwork.Source O R) (b : A s.1) :
    Circuit.inputTransform (readWeights p hO R C hRC Chigh Q) x (.inr ⟨s,b⟩) =
      x (directPort p hO R s b).1 (directPort p hO R s b).2 :=
  portDelta_sum _ x

theorem inputTransform_own (p : DiscreteProb (∀ i, O i))
    (hO : ManyGateNetwork.PositiveOriginalMarginals p) (R C : I) (hRC : R ≠ C)
    (Chigh : A C) (Q : ℕ)
    (x : (s : ManyGateNetwork.Source (InputTypes O A R Q) R) → A s.1 → ℝ)
    (t : O R) (b : A R) :
    Circuit.inputTransform (readWeights p hO R C hRC Chigh Q) x (.inl (t,b)) =
      (∑ n : Fin Q, x (ownPort R C hRC Chigh t b n).1 (ownPort R C hRC Chigh t b n).2)/Q := by
  classical
  unfold Circuit.inputTransform readWeights
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  calc
    _ = ∑ s, ∑ n : Fin Q, ∑ a, portDelta (ownPort R C hRC Chigh t b n) ⟨s,a⟩ * x s a := by
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_comm
    _ = ∑ n : Fin Q, ∑ s, ∑ a, portDelta (ownPort R C hRC Chigh t b n) ⟨s,a⟩ * x s a := Finset.sum_comm
    _ = _ := by simp only [portDelta_sum]

#print axioms inputTransform_own
end KM.ProbeNetwork
