import KM.TimeAgentFeedback
import KM.FeedbackDrift

/-!
# The actual finite-prefix forward-backward system

Source: `260908main5.tex`, lines 343–381, 527–550 and 897–920.  The sample space,
common prior and prefix observations are those of `NoisePrior`, fixed before
any strategy.  The forward state below is computed from the actual strategy;
the backward state is its actual prefix-conditional terminal payoff.  Full
prefixes, not just the current state, remain available to strategies.

This module proves the finite recursion and its equilibrium interpretation.
It does not assert any PDE comparison or identify a measure-theoretic filtration.
-/

noncomputable section
namespace KM.TimeAgentDynamics

open TimeAgentFeedback NoisePrior NoiseMoments Regularization
open scoped BigOperators

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
local instance dynamicsCoordinateDecidableEq : DecidableEq (Coordinate I A) := Classical.decEq _

/-- The full vector of behavioral probabilities at date k on a fixed path. -/
def control {N : ℕ} (x : Strategy I A N) (ω : Path I A N)
    (k : Fin N) : StateSpace I A :=
  WithLp.toLp 2 (fun c => x.val ⟨c.1, observe ω k⟩ c.2)

/-- The next Rademacher vector; its index k corresponds to ξ_{k+1} in TeX. -/
def bitStep {N : ℕ} (ω : Path I A N) (k : Fin N) : StateSpace I A :=
  WithLp.toLp 2 (increment ω k)

/-- Sum of the first k entries of an N-term vector sequence. -/
def initialSum {E : Type*} [AddCommMonoid E] {N : ℕ}
    (v : Fin N → E) (k : ℕ) (hk : k ≤ N) : E :=
  ∑ j : Fin k, v (Fin.castLE hk j)

@[simp] theorem initialSum_zero {E : Type*} [AddCommMonoid E] {N : ℕ}
    (v : Fin N → E) : initialSum v 0 (Nat.zero_le N) = 0 := by
  simp [initialSum]

theorem initialSum_succ {E : Type*} [AddCommMonoid E] {N k : ℕ}
    (v : Fin N → E) (hk : k < N) :
    initialSum v (k+1) hk = initialSum v k (Nat.le_of_lt hk) + v ⟨k,hk⟩ := by
  unfold initialSum
  rw [Fin.sum_univ_castSucc]
  rfl

@[simp] theorem initialSum_terminal {E : Type*} [AddCommMonoid E] {N : ℕ}
    (v : Fin N → E) : initialSum v N le_rfl = ∑ k, v k := by
  rfl

/-- Arbitrary behavioral controls use their whole observed prefix. -/
theorem control_prefix_invariant {N : ℕ} (x : Strategy I A N) (k : Fin N)
    {ω ω' : Path I A N}
    (h : history k.val (Nat.le_of_lt k.isLt) ω =
      history k.val (Nat.le_of_lt k.isLt) ω') : control x ω k = control x ω' k := by
  have ho : observe ω k = observe ω' k := congrArg (Sigma.mk k) h
  unfold control
  rw [ho]

/-- The actual state accumulated before date k, with h=1/N. -/
def forwardState {N : ℕ} (ν : ℝ) (x : Strategy I A N) (ω : Path I A N)
    (k : ℕ) (hk : k ≤ N) : StateSpace I A :=
  initialSum (fun j => (1 / (N : ℝ)) • control x ω j +
    (ν / Real.sqrt (N : ℝ)) • bitStep ω j) k hk

/-- The accumulated state is also adapted to the full prefix. -/
theorem forwardState_prefix_invariant {N k : ℕ} (ν : ℝ) (x : Strategy I A N)
    (hk : k ≤ N) {ω ω' : Path I A N}
    (h : history k hk ω = history k hk ω') :
    forwardState ν x ω k hk = forwardState ν x ω' k hk := by
  unfold forwardState initialSum
  apply Finset.sum_congr rfl
  intro j _
  have hc : control x ω (Fin.castLE hk j) = control x ω' (Fin.castLE hk j) := by
    apply control_prefix_invariant
    exact congrArg (truncateHistory (Nat.le_of_lt j.isLt)) h
  have hb : bitStep ω (Fin.castLE hk j) = bitStep ω' (Fin.castLE hk j) := by
    have he : ω (Fin.castLE hk j) = ω' (Fin.castLE hk j) := congrFun h j
    unfold bitStep increment
    rw [he]
  dsimp only
  rw [hc,hb]

@[simp] theorem forwardState_zero {N : ℕ} (ν : ℝ) (x : Strategy I A N)
    (ω : Path I A N) : forwardState ν x ω 0 (Nat.zero_le N) = 0 := by
  exact initialSum_zero _

/-- The strategy-dependent forward recursion before imposing equilibrium. -/
theorem forwardState_succ {N : ℕ} (ν : ℝ) (x : Strategy I A N)
    (ω : Path I A N) (k : Fin N) :
    forwardState ν x ω (k.val+1) k.isLt =
      forwardState ν x ω k.val (Nat.le_of_lt k.isLt) +
        (1 / (N : ℝ)) • control x ω k +
        (ν / Real.sqrt (N : ℝ)) • bitStep ω k := by
  rw [forwardState, initialSum_succ]
  exact (add_assoc _ _ _).symm

/-- The same noise coefficient as the source's ν√h. -/
theorem noise_coefficient (ν : ℝ) (N : ℕ) :
    ν / Real.sqrt (N : ℝ) = ν * Real.sqrt (1 / (N : ℝ)) := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  ring

theorem vector_sum_apply {B : Type*} [Fintype B] (v : B → StateSpace I A)
    (c : Coordinate I A) : (∑ b, v b) c = ∑ b, v b c :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Coordinate I A => ℝ) c) _ _

/-- Agreement with the previously defined scaled noise increments. -/
theorem noise_step_eq_scaledIncrement {N : ℕ} (ν : ℝ) (ω : Path I A N)
    (k : Fin N) :
    (ν / Real.sqrt (N : ℝ)) • bitStep ω k =
      WithLp.toLp 2 (scaledIncrement ν (1 / (N : ℝ)) ω k) := by
  ext c
  change (ν / Real.sqrt (N : ℝ)) * increment ω k c =
    (ν * Real.sqrt (1 / (N : ℝ))) * increment ω k c
  rw [noise_coefficient]

/-- The terminal accumulated state is exactly Z^N(x)+νW_N^N, with no
restriction to a selected equilibrium or to a selected set of paths. -/
theorem forwardState_terminal {N : ℕ} (ν : ℝ) (x : Strategy I A N)
    (ω : Path I A N) : forwardState ν x ω N le_rfl = terminalState ν x ω := by
  ext c
  simp only [forwardState, initialSum_terminal, vector_sum_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, control, bitStep, PiLp.toLp_apply,
    terminalState, Z, dateBlock, terminalWalk, dateWeight]
  rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  ring

/-- The actual conditional terminal evaluation vector, at every date 0,…,N. -/
def backwardState {N : ℕ} (V : StateSpace I A → StateSpace I A) (ν : ℝ)
    (x : Strategy I A N) (k : ℕ) (hk : k ≤ N) (ω : Path I A N) : StateSpace I A :=
  WithLp.toLp 2 (fun c => prefixExpectation k hk
    (fun v => V (terminalState ν x v) c) ω)

/-- Y is the conditional evaluation of the terminal state of this very
same forward process. -/
theorem backwardState_eq_conditional_forwardTerminal {N : ℕ}
    (V : StateSpace I A → StateSpace I A) (ν : ℝ) (x : Strategy I A N)
    (k : ℕ) (hk : k ≤ N) (ω : Path I A N) :
    backwardState V ν x k hk ω = WithLp.toLp 2 (fun c => prefixExpectation k hk
      (fun v => V (forwardState ν x v N le_rfl) c) ω) := by
  simp only [forwardState_terminal]
  rfl

/-- Y is adapted to the complete prefix. -/
theorem backwardState_prefix_invariant {N k : ℕ}
    (V : StateSpace I A → StateSpace I A) (ν : ℝ) (x : Strategy I A N)
    (hk : k ≤ N) {ω ω' : Path I A N} (h : history k hk ω = history k hk ω') :
    backwardState V ν x k hk ω = backwardState V ν x k hk ω' := by
  ext c
  exact congrArg (fun hist => conditionalValue (pathPrior N) (history k hk)
    (fun v => V (terminalState ν x v) c) hist) h

@[simp] theorem backwardState_terminal {N : ℕ}
    (V : StateSpace I A → StateSpace I A) (ν : ℝ) (x : Strategy I A N)
    (ω : Path I A N) : backwardState V ν x N le_rfl ω = V (terminalState ν x ω) := by
  ext c
  exact prefix_terminal _ ω

/-- E[Y_l|F_k]=Y_k for every k≤l≤N, component by component. -/
theorem backwardState_tower {N k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N)
    (V : StateSpace I A → StateSpace I A) (ν : ℝ) (x : Strategy I A N)
    (ω : Path I A N) :
    WithLp.toLp 2 (fun c => prefixExpectation k (hkl.trans hl)
      (fun v => backwardState V ν x l hl v c) ω) =
      backwardState V ν x k (hkl.trans hl) ω := by
  ext c
  exact prefix_tower hkl hl _ ω

/-- The one-step backward martingale recursion in eq:discrete_system. -/
theorem backwardState_succ {N : ℕ} (V : StateSpace I A → StateSpace I A)
    (ν : ℝ) (x : Strategy I A N) (k : Fin N) (ω : Path I A N) :
    backwardState V ν x k.val (Nat.le_of_lt k.isLt) ω =
      WithLp.toLp 2 (fun c => prefixExpectation k.val (Nat.le_of_lt k.isLt)
        (fun v => backwardState V ν x (k.val+1) k.isLt v c) ω) :=
  (backwardState_tower (Nat.le_succ k.val) k.isLt V ν x ω).symm

/-- At an observed original type, the Y block is exactly the conditional
vector appearing in the actual feedback game. -/
theorem feedback_eq_backwardState {N : ℕ} (V : StateSpace I A → StateSpace I A)
    (ν η : ℝ) (x : Strategy I A N) (k : Fin N) (ω : Path I A N) (i : I) (a : A i) :
    feedback V ν η x ⟨i,observe ω k⟩ a =
      backwardState V ν x k.val (Nat.le_of_lt k.isLt) ω ⟨i,a⟩ -
        2*η*x.val ⟨i,observe ω k⟩ a := by
  change prefixConditionalMean (observe ω k)
      (fun v => V (terminalState ν x v) ⟨i,a⟩) - 2*η*x.val ⟨i,observe ω k⟩ a =
    prefixExpectation k.val (Nat.le_of_lt k.isLt)
      (fun v => V (terminalState ν x v) ⟨i,a⟩) ω - 2*η*x.val ⟨i,observe ω k⟩ a
  rw [prefixExpectation_eq_prefixConditionalMean]

/-- All finite prefix types are covered: the reverse implication uses that
every prefix has a full-path continuation. The coefficient is exactly 2η. -/
theorem feedback_equilibrium_iff_response {N : ℕ} [∀ i, Nonempty (A i)]
    (V : StateSpace I A → StateSpace I A) (ν : ℝ) {η : ℝ} (hη : 0 < η)
    (x : Strategy I A N) : IsFeedbackEquilibrium V ν η x ↔
      ∀ (k : Fin N) (ω : Path I A N) (i : I),
        x.val ⟨i,observe ω k⟩ = response η
          (fun a => backwardState V ν x k.val (Nat.le_of_lt k.isLt) ω ⟨i,a⟩) := by
  constructor
  · intro hx k ω i
    apply (support_iff_eq_response hη (x.property ⟨i,observe ω k⟩)).mp
    have hs := hx ⟨i,observe ω k⟩
    have heq : feedback V ν η x ⟨i,observe ω k⟩ =
        (fun a => backwardState V ν x k.val (Nat.le_of_lt k.isLt) ω ⟨i,a⟩ -
          2*η*x.val ⟨i,observe ω k⟩ a) := by
      funext a
      exact feedback_eq_backwardState V ν η x k ω i a
    rw [heq] at hs
    exact hs
  · intro hx c
    obtain ⟨ω,hω⟩ := observe_reachable c.2
    have hs := (support_iff_eq_response hη (x.property ⟨c.1,observe ω c.2.1⟩)).mpr
      (hx c.2.1 ω c.1)
    have heq : (fun a => backwardState V ν x c.2.1.val
        (Nat.le_of_lt c.2.1.isLt) ω ⟨c.1,a⟩ -
          2*η*x.val ⟨c.1,observe ω c.2.1⟩ a) =
        feedback V ν η x ⟨c.1,observe ω c.2.1⟩ := by
      funext a
      exact (feedback_eq_backwardState V ν η x c.2.1 ω c.1 a).symm
    rw [heq,hω] at hs
    exact hs

/-- The actual control vector equals the previously constructed many-player
bounded Lipschitz drift, in every feedback equilibrium. -/
theorem equilibrium_control_eq_drift {N : ℕ} [∀ i, Nonempty (A i)]
    (V : StateSpace I A → StateSpace I A) (ν : ℝ) {η : ℝ} (hη : 0 < η)
    (x : Strategy I A N) (hx : IsFeedbackEquilibrium V ν η x)
    (k : Fin N) (ω : Path I A N) :
    control x ω k = Analysis.feedbackDrift η
      (backwardState V ν x k.val (Nat.le_of_lt k.isLt) ω) := by
  ext c
  exact congrFun ((feedback_equilibrium_iff_response V ν hη x).mp hx k ω c.1) c.2

/-- Forward equation of the actual finite forward-backward system. -/
theorem equilibrium_forward_recursion {N : ℕ} [∀ i, Nonempty (A i)]
    (V : StateSpace I A → StateSpace I A) (ν : ℝ) {η : ℝ} (hη : 0 < η)
    (x : Strategy I A N) (hx : IsFeedbackEquilibrium V ν η x)
    (k : Fin N) (ω : Path I A N) :
    forwardState ν x ω (k.val+1) k.isLt =
      forwardState ν x ω k.val (Nat.le_of_lt k.isLt) +
        (1 / (N : ℝ)) • Analysis.feedbackDrift η
          (backwardState V ν x k.val (Nat.le_of_lt k.isLt) ω) +
        (ν * Real.sqrt (1 / (N : ℝ))) • bitStep ω k := by
  rw [forwardState_succ, equilibrium_control_eq_drift V ν hη x hx, noise_coefficient]

/-- Every actual feedback equilibrium yields the finite adapted system of
`eq:discrete_system`. No Markov restriction and no PDE hypothesis is present. -/
theorem feedback_equilibrium_discrete_system {N : ℕ} (_hN : 0 < N)
    [∀ i, Nonempty (A i)] (V : StateSpace I A → StateSpace I A) (ν : ℝ)
    {η : ℝ} (hη : 0 < η) (x : Strategy I A N) (hx : IsFeedbackEquilibrium V ν η x) :
    (∀ ω, forwardState ν x ω 0 (Nat.zero_le N) = 0) ∧
    (∀ ω, forwardState ν x ω N le_rfl = terminalState ν x ω) ∧
    (∀ ω, backwardState V ν x N le_rfl ω = V (forwardState ν x ω N le_rfl)) ∧
    (∀ (k : Fin N) ω, forwardState ν x ω (k.val+1) k.isLt =
      forwardState ν x ω k.val (Nat.le_of_lt k.isLt) +
        (1 / (N : ℝ)) • Analysis.feedbackDrift η
          (backwardState V ν x k.val (Nat.le_of_lt k.isLt) ω) +
        (ν * Real.sqrt (1 / (N : ℝ))) • bitStep ω k) ∧
    (∀ (k : Fin N) ω, backwardState V ν x k.val (Nat.le_of_lt k.isLt) ω =
      WithLp.toLp 2 (fun c => prefixExpectation k.val (Nat.le_of_lt k.isLt)
        (fun v => backwardState V ν x (k.val+1) k.isLt v c) ω)) ∧
    (∀ (k : ℕ) (hk : k ≤ N) (ω ω' : Path I A N),
      history k hk ω = history k hk ω' →
        forwardState ν x ω k hk = forwardState ν x ω' k hk ∧
        backwardState V ν x k hk ω = backwardState V ν x k hk ω') := by
  refine ⟨forwardState_zero ν x, forwardState_terminal ν x, ?_,
    equilibrium_forward_recursion V ν hη x hx, backwardState_succ V ν x, ?_⟩
  · intro ω
    rw [forwardState_terminal, backwardState_terminal]
  · intro k hk ω ω' h
    exact ⟨forwardState_prefix_invariant ν x hk h, backwardState_prefix_invariant V ν x hk h⟩

#print axioms forwardState_terminal
#print axioms backwardState_tower
#print axioms feedback_equilibrium_iff_response
#print axioms equilibrium_forward_recursion
#print axioms feedback_equilibrium_discrete_system
end KM.TimeAgentDynamics
