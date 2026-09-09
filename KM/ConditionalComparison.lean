import KM.ConditionalNoiseExpansion
import KM.FiniteNoiseBounds
import KM.TimeAgentDynamics

/-!
# From actual finite conditional expectations to uniform comparison

Source: `260908main5.tex`, lines 1681–1724. The finite-sup recurrence is
derived from the actual conditional expectation, not assumed. Intermediate
theorems explicitly display the local consistency estimate and response
condition. They do not assert existence or regularity of a PDE solution.
-/

noncomputable section
namespace KM.ConditionalComparison
open NoisePrior NoiseMoments
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The conditional one-step error estimate, before taking a supremum. -/
theorem conditional_error_bound {Ω : Type} [Fintype Ω] (p : DiscreteProb Ω)
    (Ynext Qnext : Ω → E) (Y Q b : E) (A : E →L[ℝ] E) (f : E → E)
    {h L Lf ρ R : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hLf : 0 ≤ Lf)
    (hA : ‖A‖ ≤ L) (hf : ∀ y z, ‖f y-f z‖ ≤ Lf*‖y-z‖)
    (hresponse : ‖b-f Y‖ ≤ ρ) (hY : Y = p.mean Ynext)
    (hconsistency : ‖p.mean Qnext-(Q+h • A (b-f Q))‖ ≤ R) :
    ‖Y-Q‖ ≤ ‖p.mean (fun ω => Ynext ω-Qnext ω)‖ +
      h*L*(ρ+Lf*‖Y-Q‖)+R := by
  have hbf : ‖b-f Q‖ ≤ ρ+Lf*‖Y-Q‖ := by
    calc
      _ ≤ ‖b-f Y‖+‖f Y-f Q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hresponse (hf Y Q)
  have hlin : ‖h • A (b-f Q)‖ ≤ h*L*(ρ+Lf*‖Y-Q‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    calc
      h*‖A (b-f Q)‖ ≤ h*(‖A‖*‖b-f Q‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) hh
      _ ≤ h*(L*‖b-f Q‖) := by gcongr
      _ ≤ h*(L*(ρ+Lf*‖Y-Q‖)) := by gcongr
      _ = _ := by ring
  have hid : Y-Q = p.mean (fun ω => Ynext ω-Qnext ω) +
      (p.mean Qnext-(Q+h • A (b-f Q)))+h • A (b-f Q) := by
    rw [DiscreteProb.mean_sub, ← hY]
    abel
  calc
    ‖Y-Q‖ = ‖p.mean (fun ω => Ynext ω-Qnext ω) +
        (p.mean Qnext-(Q+h • A (b-f Q)))+h • A (b-f Q)‖ := congrArg norm hid
    _ ≤ (‖p.mean (fun ω => Ynext ω-Qnext ω)‖+
        ‖p.mean Qnext-(Q+h • A (b-f Q))‖)+‖h • A (b-f Q)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := by linarith

variable {D : Type} [Fintype D]
local instance conditionalComparisonDDecidableEq : DecidableEq D := Classical.decEq D

/-- Supremum over every full noise path. This is Mathlib's actual finite
function sup norm, not an extra scalar sequence supplied as data. -/
def errorSup {N : ℕ} (Y Q : ℕ → NoisePath D N → E) (k : ℕ) : ℝ :=
  ‖fun ω => Y k ω-Q k ω‖

theorem error_le_errorSup {N : ℕ} (Y Q : ℕ → NoisePath D N → E)
    (k : ℕ) (ω : NoisePath D N) : ‖Y k ω-Q k ω‖ ≤ errorSup Y Q k := by
  change ‖Y k ω-Q k ω‖ ≤ ‖fun v => Y k v-Q k v‖
  exact norm_le_pi_norm (fun v => Y k v-Q k v) ω

/-- The scalar backward recurrence follows from conditional expectations at
all prefixes and from their norm contraction. No recurrence is an input. -/
theorem prefix_errorSup_recurrence {N : ℕ}
    (Y Q : ℕ → NoisePath D N → E) (b : Fin N → NoisePath D N → E)
    (A : Fin N → NoisePath D N → E →L[ℝ] E) (f : E → E)
    {h L Lf ρ R : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hLf : 0 ≤ Lf)
    (hA : ∀ k ω, ‖A k ω‖ ≤ L) (hf : ∀ y z, ‖f y-f z‖ ≤ Lf*‖y-z‖)
    (hresponse : ∀ k ω, ‖b k ω-f (Y k.val ω)‖ ≤ ρ)
    (hY : ∀ k ω, Y k.val ω = (prefixLaw (observe ω k)).mean (Y (k.val+1)))
    (hconsistency : ∀ k ω,
      ‖(prefixLaw (observe ω k)).mean (Q (k.val+1))-
        (Q k.val ω+h • A k ω (b k ω-f (Q k.val ω)))‖ ≤ R) :
    ∀ k : Fin N, (1-h*(L*Lf))*errorSup Y Q k.val ≤
      errorSup Y Q (k.val+1)+h*L*ρ+R := by
  intro k
  have hpoint (ω : NoisePath D N) : ‖Y k.val ω-Q k.val ω‖ ≤
      errorSup Y Q (k.val+1)+h*L*(ρ+Lf*errorSup Y Q k.val)+R := by
    have hp := conditional_error_bound (prefixLaw (observe ω k))
      (Y (k.val+1)) (Q (k.val+1)) (Y k.val ω) (Q k.val ω)
      (b k ω) (A k ω) f hh hL hLf (hA k ω) hf (hresponse k ω) (hY k ω)
      (hconsistency k ω)
    have hm : ‖(prefixLaw (observe ω k)).mean (fun v => Y (k.val+1) v-Q (k.val+1) v)‖ ≤
        errorSup Y Q (k.val+1) :=
      DiscreteProb.norm_mean_le _ _ (error_le_errorSup Y Q (k.val+1))
    have hcur := error_le_errorSup Y Q k.val ω
    calc
      _ ≤ _ := hp
      _ ≤ _ := by gcongr
  have hsup : errorSup Y Q k.val ≤
      errorSup Y Q (k.val+1)+h*L*(ρ+Lf*errorSup Y Q k.val)+R :=
    (pi_norm_le_iff_of_nonempty (fun ω => Y k.val ω-Q k.val ω)).mpr hpoint
  nlinarith [hsup]

/-- Uniform backward comparison on the actual h=1/N grid, for every history.
The terminal equality, local consistency, response bound and actual backward
conditional identity remain explicit inputs; the sup recurrence is proved. -/
theorem prefix_backward_comparison {N : ℕ} (hN : 0 < N)
    (Y Q : ℕ → NoisePath D N → E) (b : Fin N → NoisePath D N → E)
    (A : Fin N → NoisePath D N → E →L[ℝ] E) (f : E → E)
    {L Lf ρ C γ : ℝ} (hL : 0 ≤ L) (hLf : 0 ≤ Lf) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hsmall : (1/(N : ℝ))*(L*Lf) ≤ 1/2)
    (hA : ∀ k ω, ‖A k ω‖ ≤ L) (hf : ∀ y z, ‖f y-f z‖ ≤ Lf*‖y-z‖)
    (hresponse : ∀ k ω, ‖b k ω-f (Y k.val ω)‖ ≤ ρ)
    (hY : ∀ k ω, Y k.val ω = (prefixLaw (observe ω k)).mean (Y (k.val+1)))
    (hterminal : ∀ ω, Y N ω = Q N ω)
    (hconsistency : ∀ k ω,
      ‖(prefixLaw (observe ω k)).mean (Q (k.val+1))-
        (Q k.val ω+(1/(N : ℝ)) • A k ω (b k ω-f (Q k.val ω)))‖ ≤
          C*(1/(N : ℝ))^(1+γ)) :
    ∀ k ≤ N, errorSup Y Q k ≤
      Real.exp (2*(L*Lf))*(L*ρ+C*(1/(N : ℝ))^γ) := by
  have hh : 0 < 1/(N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hgrid : (N : ℝ)*(1/(N : ℝ)) = 1 := by
    field_simp
  apply backward_noise_bound hh (mul_nonneg hL hLf) hL hρ hC hgrid hsmall
  · intro k _
    exact norm_nonneg _
  · have he : (fun ω => Y N ω-Q N ω) = (0 : NoisePath D N → E) := by
      funext ω
      simp only [hterminal, sub_self, Pi.zero_apply]
    rw [errorSup, he, norm_zero]
  · intro k hk
    exact prefix_errorSup_recurrence Y Q b A f hh.le hL hLf hA hf hresponse hY
      hconsistency ⟨k,hk⟩

/-- Subtracting two forward recursions with the same noise cancels that
noise pathwise, before any expectation is taken. -/
theorem common_noise_difference_bound (X Xnext Xhat XhatNext b bhat ξ : E)
    {h : ℝ} (hh : 0 ≤ h)
    (hX : Xnext = X+h • b+ξ) (hhat : XhatNext = Xhat+h • bhat+ξ) :
    ‖Xnext-XhatNext‖ ≤ ‖X-Xhat‖+h*‖b-bhat‖ := by
  have he : Xnext-XhatNext = (X-Xhat)+h • (b-bhat) := by
    rw [hX,hhat,smul_sub]
    abel
  rw [he]
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh] using norm_add_le (X-Xhat) (h • (b-bhat))

/-- A backward error bound controls the difference from canonical feedback,
using only the two displayed global Lipschitz bounds. -/
theorem control_difference_bound (X Xhat Y b : E) (v f : E → E)
    {Lv Lf ρ K : ℝ} (hLv : 0 ≤ Lv) (hLf : 0 ≤ Lf)
    (hv : ∀ y z, ‖v y-v z‖ ≤ Lv*‖y-z‖)
    (hf : ∀ y z, ‖f y-f z‖ ≤ Lf*‖y-z‖)
    (hresponse : ‖b-f Y‖ ≤ ρ) (hback : ‖Y-v X‖ ≤ K) :
    ‖b-f (v Xhat)‖ ≤ (ρ+Lf*K)+(Lf*Lv)*‖X-Xhat‖ := by
  have hfirst : ‖b-f (v X)‖ ≤ ρ+Lf*K := by
    calc
      _ ≤ ‖b-f Y‖+‖f Y-f (v X)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ρ+Lf*‖Y-v X‖ := add_le_add hresponse (hf _ _)
      _ ≤ _ := by gcongr
  calc
    _ ≤ ‖b-f (v X)‖+‖f (v X)-f (v Xhat)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (ρ+Lf*K)+Lf*‖v X-v Xhat‖ := add_le_add hfirst (hf _ _)
    _ ≤ (ρ+Lf*K)+Lf*(Lv*‖X-Xhat‖) := by
      gcongr
      exact hv X Xhat
    _ = _ := by ring

/-- Forward and control comparisons on every full path after a uniform
backward bound. The displayed recursions are actual vector recursions; the
scalar Gronwall recurrence is derived by cancellation of the common noise. -/
theorem forward_comparison_all_paths {Ω : Type*} {N : ℕ}
    (X Xhat Y : ℕ → Ω → E) (b ξ : Fin N → Ω → E)
    (v : ℕ → E → E) (f : E → E) {h Lv Lf ρ K : ℝ}
    (hh : 0 ≤ h) (hLv : 0 ≤ Lv) (hLf : 0 ≤ Lf) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hgrid : (N : ℝ)*h = 1) (hinit : ∀ ω, X 0 ω = Xhat 0 ω)
    (hv : ∀ k < N, ∀ y z, ‖v k y-v k z‖ ≤ Lv*‖y-z‖)
    (hf : ∀ y z, ‖f y-f z‖ ≤ Lf*‖y-z‖)
    (hresponse : ∀ k ω, ‖b k ω-f (Y k.val ω)‖ ≤ ρ)
    (hback : ∀ (k : Fin N) ω, ‖Y k.val ω-v k.val (X k.val ω)‖ ≤ K)
    (hX : ∀ k ω, X (k.val+1) ω = X k.val ω+h • b k ω+ξ k ω)
    (hhat : ∀ k ω, Xhat (k.val+1) ω =
      Xhat k.val ω+h • f (v k.val (Xhat k.val ω))+ξ k ω) :
    (∀ ω k, k ≤ N → ‖X k ω-Xhat k ω‖ ≤ Real.exp (Lf*Lv)*(ρ+Lf*K)) ∧
    (∀ k ω, ‖b k ω-f (v k.val (Xhat k.val ω))‖ ≤
      (1+(Lf*Lv)*Real.exp (Lf*Lv))*(ρ+Lf*K)) := by
  have hcontrol (k : Fin N) (ω : Ω) :
      ‖b k ω-f (v k.val (Xhat k.val ω))‖ ≤
        (ρ+Lf*K)+(Lf*Lv)*‖X k.val ω-Xhat k.val ω‖ :=
    control_difference_bound _ _ _ _ _ _ hLv hLf (hv _ k.isLt) hf (hresponse k ω) (hback k ω)
  have hstate (ω : Ω) : ∀ k ≤ N,
      ‖X k ω-Xhat k ω‖ ≤ Real.exp (Lf*Lv)*(ρ+Lf*K) := by
    apply forward_noise_bound hh (mul_nonneg hLf hLv) (by positivity) hgrid
    · simp only [hinit,sub_self,norm_zero]
    · intro k hk
      have ht := common_noise_difference_bound _ _ _ _ _ _ _ hh
        (hX ⟨k,hk⟩ ω) (hhat ⟨k,hk⟩ ω)
      have hc := mul_le_mul_of_nonneg_left (hcontrol ⟨k,hk⟩ ω) hh
      dsimp only at ht hc
      nlinarith
  refine ⟨hstate, ?_⟩
  intro k ω
  exact control_error_from_state_error (mul_nonneg hLf hLv)
    (hstate ω k.val k.isLt.le) (hcontrol k ω)

section ActualDynamics
open TimeAgentFeedback TimeAgentDynamics
variable {I : Type} [Fintype I] {Act : I → Type} [∀ i, Fintype (Act i)]
local instance comparisonCoordinateDecidableEq : DecidableEq (Coordinate I Act) := Classical.decEq _

/-- The already constructed actual backward state satisfies the vector
conditional identity under `prefixLaw`, not merely coordinatewise quotients. -/
theorem actual_backwardState_succ_mean {N : ℕ}
    (V : StateSpace I Act → StateSpace I Act) (ν : ℝ) (x : Strategy I Act N)
    (k : Fin N) (ω : Path I Act N) :
    backwardState V ν x k.val (Nat.le_of_lt k.isLt) ω =
      (prefixLaw (observe ω k)).mean (backwardState V ν x (k.val+1) k.isLt) := by
  rw [backwardState_succ]
  ext c
  change prefixExpectation k.val (Nat.le_of_lt k.isLt)
    (fun v => backwardState V ν x (k.val+1) k.isLt v c) ω = _
  rw [prefixExpectation_eq_prefixConditionalMean]
  have he := DiscreteProb.mean_clm (prefixLaw (observe ω k)) (EuclideanSpace.proj c)
    (backwardState V ν x (k.val+1) k.isLt)
  change (prefixLaw (observe ω k)).mean
    (fun v => backwardState V ν x (k.val+1) k.isLt v c) = _ at he
  rw [prefixLaw_mean_real] at he
  exact he

/-- On a fixed full-prefix event the actual forward state and behavioral
control are fixed. Only the next actual innovation remains random. -/
theorem actual_forwardState_succ_on_prefix {N : ℕ} (ν : ℝ) (x : Strategy I Act N)
    (k : Fin N) (ω₀ ω : Path I Act N) (hω : ω ∈ prefixEvent (observe ω₀ k)) :
    forwardState ν x ω (k.val+1) k.isLt =
      forwardState ν x ω₀ k.val (Nat.le_of_lt k.isLt) +
        displacement (1/(N : ℝ)) ν (control x ω₀ k) (observe ω₀ k) ω := by
  have ho : observe ω k = observe ω₀ k := hω
  have hh : history k.val (Nat.le_of_lt k.isLt) ω =
      history k.val (Nat.le_of_lt k.isLt) ω₀ := by
    simpa only [observe, Sigma.mk.inj_iff, heq_eq_eq, true_and] using ho
  have hX := forwardState_prefix_invariant ν x (Nat.le_of_lt k.isLt) hh
  have hb := control_prefix_invariant x k hh
  rw [forwardState_succ, hX, hb, noise_step_eq_scaledIncrement]
  change _ = _ + ((1/(N : ℝ)) • control x ω₀ k +
    WithLp.toLp 2 (scaledIncrement ν (1/(N : ℝ)) ω k))
  exact add_assoc _ _ _

/-- Freeze a history-dependent actual state/control inside the conditional
one-step expectation. This is the connection to the analytic consistency
lemma, whose position and drift arguments are fixed at the chosen prefix. -/
theorem actual_forwardState_succ_mean {N : ℕ} (ν : ℝ) (x : Strategy I Act N)
    (k : Fin N) (ω₀ : Path I Act N) (φ : StateSpace I Act → E) :
    (prefixLaw (observe ω₀ k)).mean
      (fun ω => φ (forwardState ν x ω (k.val+1) k.isLt)) =
    (prefixLaw (observe ω₀ k)).mean
      (fun ω => φ (forwardState ν x ω₀ k.val (Nat.le_of_lt k.isLt) +
        displacement (1/(N : ℝ)) ν (control x ω₀ k) (observe ω₀ k) ω)) := by
  apply DiscreteProb.condition_mean_congr
  intro ω hω
  dsimp only
  rw [actual_forwardState_succ_on_prefix ν x k ω₀ ω hω]

end ActualDynamics

end KM.ConditionalComparison
