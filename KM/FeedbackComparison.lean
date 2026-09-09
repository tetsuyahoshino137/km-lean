import KM.ConditionalComparison
import KM.IndexedOneStep

/-!
# Actual feedback-system comparison with explicit analytic inputs

The regularity and PDE hypotheses below concern the actual derivatives of v.
They are retained as inputs: existence of such a v is not proved here.
-/
noncomputable section
namespace KM.ConditionalComparison
open NoisePrior NoiseMoments TimeAgentFeedback TimeAgentDynamics
open scoped BigOperators

variable {D : Type} [Fintype D]
local instance feedbackComparisonDDecidableEq : DecidableEq D := Classical.decEq D

def consistencyBound (d : ℕ) (ν β B Hs Ht Hd Hm HM : ℝ) : ℝ :=
  Ht+Hd*B+ν^2*(d : ℝ)*Hm/2+HM*B^2/2+Hs*(B+ν*Real.sqrt d)^(2+β)

theorem consistencyBound_nonneg (d : ℕ) {ν β B Hs Ht Hd Hm HM : ℝ}
    (hν : 0 ≤ ν) (hB : 0 ≤ B) (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht)
    (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM) :
    0 ≤ consistencyBound d ν β B Hs Ht Hd Hm HM := by
  unfold consistencyBound
  positivity

theorem grid_time_mem {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ N) :
    (k : ℝ)/(N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · exact (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk)

theorem grid_next_time (N k : ℕ) :
    ((k+1 : ℕ) : ℝ)/(N : ℝ) = (k : ℝ)/(N : ℝ)+1/(N : ℝ) := by
  rw [Nat.cast_add_one,add_div]

/-- The proved local Taylor estimate on the actual grid, using global
regularity hypotheses with constants independent of N and the chosen path. -/
theorem uniform_one_step_on_grid {N : ℕ} (hN : 0 < N) (k : Fin N)
    (hist : PrefixType D N) (v vt : ℝ → EuclideanSpace ℝ D → EuclideanSpace ℝ D)
    (x b : EuclideanSpace ℝ D) {ν β B Hs Ht Hd Hm HM : ℝ}
    (hν : 0 ≤ ν) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hB : 0 ≤ B)
    (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht) (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hb : ‖b‖ ≤ B)
    (hspace : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (v t))
    (hholder : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖fderiv ℝ (fderiv ℝ (v t)) y-fderiv ℝ (fderiv ℝ (v t)) z‖ ≤ Hs*‖y-z‖^β)
    (hderiv : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun r => v r x) (vt t x) (Set.Icc (0 : ℝ) 1) t)
    (htHolder : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y,
      ‖vt s y-vt t y‖ ≤ Ht*|s-t|^(β/2))
    (hfirst : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y,
      ‖fderiv ℝ (v s) y-fderiv ℝ (v t) y‖ ≤ Hd*|s-t|^(β/2))
    (hsecond : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y,
      ‖fderiv ℝ (fderiv ℝ (v s)) y-fderiv ℝ (fderiv ℝ (v t)) y‖ ≤ Hm*|s-t|^(β/2))
    (hHessian : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, ‖fderiv ℝ (fderiv ℝ (v t)) y‖ ≤ HM) :
    ‖(prefixLaw hist).mean (fun ω => v ((k.val+1 : ℕ)/(N : ℝ))
      (x+displacement (1/(N : ℝ)) ν b hist ω))-
      (v (k.val/(N : ℝ)) x+(1/(N : ℝ)) •
        (vt (k.val/(N : ℝ)) x+fderiv ℝ (v (k.val/(N : ℝ))) x b+
          (ν^2/2) • InnerProductSpace.laplacian (v (k.val/(N : ℝ))) x))‖ ≤
      consistencyBound (Fintype.card D) ν β B Hs Ht Hd Hm HM*(1/(N : ℝ))^(1+β/2) := by
  have hh : 0 < 1/(N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hh1 : 1/(N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast hN)
  have ht := grid_time_mem hN k.isLt.le
  have hnext : (k.val : ℝ)/(N : ℝ)+1/(N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← grid_next_time]
    exact grid_time_mem hN k.isLt
  have hsub : Set.Icc ((k.val : ℝ)/(N : ℝ)) ((k.val : ℝ)/(N : ℝ)+1/(N : ℝ)) ⊆
      Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ht.1 hnext.2
  rw [grid_next_time]
  apply Analysis.conditional_one_step_consistency_on D hist v vt _ x b
    hh hh1 hν hβ hβ1 hB hHs hHt hHd hHm hHM hb (hspace _ hnext) (hholder _ hnext)
  · intro u hu
    exact (hderiv x u (hsub hu)).mono hsub
  · intro u hu
    exact htHolder u (hsub hu) _ ht x
  · simpa only [add_sub_cancel_left,abs_of_nonneg hh.le] using hfirst _ hnext _ ht x
  · simpa only [add_sub_cancel_left,abs_of_nonneg hh.le] using hsecond _ hnext _ ht x
  · exact hHessian _ hnext x

/-- The canonical Euler recursion on this very same finite noise path. -/
def canonicalForward {N : ℕ} (ν : ℝ)
    (v : ℝ → EuclideanSpace ℝ D → EuclideanSpace ℝ D)
    (f : EuclideanSpace ℝ D → EuclideanSpace ℝ D) (ω : NoisePath D N) : ℕ → EuclideanSpace ℝ D
  | 0 => 0
  | k+1 => if hk : k < N then
      let z := canonicalForward ν v f ω k
      z+(1/(N : ℝ)) • f (v ((k : ℝ)/(N : ℝ)) z)+noiseVector ν (1/(N : ℝ)) ω ⟨k,hk⟩
    else canonicalForward ν v f ω k

theorem canonicalForward_zero {N : ℕ} (ν : ℝ)
    (v : ℝ → EuclideanSpace ℝ D → EuclideanSpace ℝ D)
    (f : EuclideanSpace ℝ D → EuclideanSpace ℝ D) (ω : NoisePath D N) :
    canonicalForward ν v f ω 0 = 0 := rfl

theorem canonicalForward_succ {N : ℕ} (ν : ℝ)
    (v : ℝ → EuclideanSpace ℝ D → EuclideanSpace ℝ D)
    (f : EuclideanSpace ℝ D → EuclideanSpace ℝ D) (ω : NoisePath D N) (k : Fin N) :
    canonicalForward ν v f ω (k.val+1) = canonicalForward ν v f ω k.val+
      (1/(N : ℝ)) • f (v (k.val/(N : ℝ)) (canonicalForward ν v f ω k.val))+
      noiseVector ν (1/(N : ℝ)) ω k := by
  rw [canonicalForward,dif_pos k.isLt]

section ActualFeedback
variable {I : Type} [Fintype I] {Act : I → Type} [∀ i, Fintype (Act i)]
local instance feedbackComparisonCoordinateDecidableEq : DecidableEq (Coordinate I Act) := Classical.decEq _

/-- Extend the actual finite state sequence constantly beyond its terminal
index, only to use the numerical Nat-indexed iteration API. -/
def forwardSequence {N : ℕ} (ν : ℝ) (x : Strategy I Act N) (k : ℕ) (ω : Path I Act N) :
    StateSpace I Act := forwardState ν x ω (min k N) (Nat.min_le_right k N)

def backwardSequence {N : ℕ} (V : StateSpace I Act → StateSpace I Act)
    (ν : ℝ) (x : Strategy I Act N) (k : ℕ) (ω : Path I Act N) : StateSpace I Act :=
  backwardState V ν x (min k N) (Nat.min_le_right k N) ω

def comparisonSequence {N : ℕ} (v : ℝ → StateSpace I Act → StateSpace I Act)
    (ν : ℝ) (x : Strategy I Act N) (k : ℕ) (ω : Path I Act N) : StateSpace I Act :=
  v ((k : ℝ)/(N : ℝ)) (forwardSequence ν x k ω)

theorem forwardSequence_eq {N k : ℕ} (ν : ℝ) (x : Strategy I Act N)
    (hk : k ≤ N) (ω : Path I Act N) :
    forwardSequence ν x k ω = forwardState ν x ω k hk := by
  unfold forwardSequence
  congr 1
  exact min_eq_left hk

theorem backwardSequence_eq {N k : ℕ} (V : StateSpace I Act → StateSpace I Act)
    (ν : ℝ) (x : Strategy I Act N) (hk : k ≤ N) (ω : Path I Act N) :
    backwardSequence V ν x k ω = backwardState V ν x k hk ω := by
  unfold backwardSequence
  congr 1
  exact min_eq_left hk

theorem comparisonSequence_eq {N k : ℕ} (v : ℝ → StateSpace I Act → StateSpace I Act)
    (ν : ℝ) (x : Strategy I Act N) (hk : k ≤ N) (ω : Path I Act N) :
    comparisonSequence v ν x k ω = v ((k : ℝ)/(N : ℝ)) (forwardState ν x ω k hk) := by
  rw [comparisonSequence,forwardSequence_eq ν x hk ω]

/-- Intermediate actual-system theorem: local frozen consistency is an
explicit input here. The actual backward tower, response equation, terminal
condition, state adaptation and scalar error recurrence are all supplied by
proved theorems. No equilibrium is selected. -/
theorem actual_feedback_backward_from_local {N : ℕ} (hN : 0 < N)
    [∀ i, Nonempty (Act i)] (V : StateSpace I Act → StateSpace I Act)
    (v : ℝ → StateSpace I Act → StateSpace I Act) (ν : ℝ) {η L C γ : ℝ}
    (hη : 0 < η) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsmall : (1/(N : ℝ))*(L*(1/(2*η))) ≤ 1/2)
    (hterminal : ∀ z, v 1 z = V z)
    (hgradient : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (v t) z‖ ≤ L)
    (x : Strategy I Act N) (hx : IsFeedbackEquilibrium V ν η x)
    (hlocal : ∀ (k : Fin N) (ω₀ : Path I Act N),
      let z := forwardState ν x ω₀ k.val (Nat.le_of_lt k.isLt)
      let b := control x ω₀ k
      ‖(prefixLaw (observe ω₀ k)).mean (fun ω => v ((k.val+1 : ℕ)/(N : ℝ))
        (z+displacement (1/(N : ℝ)) ν b (observe ω₀ k) ω))-
        (v (k.val/(N : ℝ)) z+(1/(N : ℝ)) • fderiv ℝ (v (k.val/(N : ℝ))) z
          (b-Analysis.feedbackDrift η (v (k.val/(N : ℝ)) z)))‖ ≤
            C*(1/(N : ℝ))^(1+γ)) :
    ∀ (k : ℕ) (hk : k ≤ N) (ω : Path I Act N),
      ‖backwardState V ν x k hk ω-v ((k : ℝ)/(N : ℝ)) (forwardState ν x ω k hk)‖ ≤
        Real.exp (2*(L*(1/(2*η))))*(C*(1/(N : ℝ))^γ) := by
  let Y := backwardSequence V ν x
  let Q := comparisonSequence v ν x
  let b := fun (k : Fin N) (ω : Path I Act N) => control x ω k
  let a := fun (k : Fin N) (ω : Path I Act N) =>
    fderiv ℝ (v (k.val/(N : ℝ))) (forwardState ν x ω k.val (Nat.le_of_lt k.isLt))
  have hLf : 0 ≤ 1/(2*η) := by positivity
  have hf (y z : StateSpace I Act) :
      ‖Analysis.feedbackDrift η y-Analysis.feedbackDrift η z‖ ≤ (1/(2*η))*‖y-z‖ := by
    simpa only [dist_eq_norm] using (Analysis.feedbackDrift_lipschitz hη).dist_le_mul y z
  have hresp (k : Fin N) (ω : Path I Act N) :
      ‖b k ω-Analysis.feedbackDrift η (Y k.val ω)‖ ≤ 0 := by
    dsimp only [b,Y]
    rw [backwardSequence_eq V ν x k.isLt.le ω,equilibrium_control_eq_drift V ν hη x hx]
    simp only [sub_self,norm_zero,le_refl]
  have hback (k : Fin N) (ω : Path I Act N) :
      Y k.val ω = (prefixLaw (observe ω k)).mean (Y (k.val+1)) := by
    dsimp only [Y]
    rw [backwardSequence_eq V ν x k.isLt.le ω]
    have hfun : backwardSequence V ν x (k.val+1) = backwardState V ν x (k.val+1) k.isLt :=
      funext (fun v => backwardSequence_eq V ν x k.isLt v)
    rw [hfun]
    exact actual_backwardState_succ_mean V ν x k ω
  have hterm (ω : Path I Act N) : Y N ω = Q N ω := by
    dsimp only [Y,Q]
    rw [backwardSequence_eq V ν x le_rfl ω,comparisonSequence_eq v ν x le_rfl ω,
      backwardState_terminal,forwardState_terminal,
      div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)),hterminal]
  have hcons (k : Fin N) (ω₀ : Path I Act N) :
      ‖(prefixLaw (observe ω₀ k)).mean (Q (k.val+1))-
        (Q k.val ω₀+(1/(N : ℝ)) • a k ω₀ (b k ω₀-Analysis.feedbackDrift η (Q k.val ω₀)))‖ ≤
          C*(1/(N : ℝ))^(1+γ) := by
    dsimp only [Q,a,b]
    simp only [comparisonSequence_eq v ν x k.isLt,comparisonSequence_eq v ν x k.isLt.le]
    have hfun : comparisonSequence v ν x (k.val+1) =
        (fun ω => v ((k.val+1 : ℕ)/(N : ℝ)) (forwardState ν x ω (k.val+1) k.isLt)) :=
      funext (fun ω => comparisonSequence_eq v ν x k.isLt ω)
    rw [hfun]
    rw [actual_forwardState_succ_mean]
    exact hlocal k ω₀
  have hbnd := prefix_backward_comparison hN Y Q b a (Analysis.feedbackDrift η)
    hL hLf (le_refl 0) hC hsmall
    (fun k ω => hgradient _ (grid_time_mem hN k.isLt.le) _) hf hresp hback hterm hcons
  intro k hk ω
  have hp := (error_le_errorSup Y Q k ω).trans (hbnd k hk)
  dsimp only [Y,Q] at hp
  simpa only [backwardSequence_eq V ν x hk ω,comparisonSequence_eq v ν x hk ω,mul_zero,zero_add] using hp

/-- Conditional on the displayed actual PDE and global regularity inputs,
every actual feedback equilibrium has the source's uniform backward bound.
Neither local consistency, the conditional-moment identities, the backward
tower nor the scalar recurrence is an additional assumption. -/
theorem actual_feedback_backward_comparison {N : ℕ} (hN : 0 < N)
    [∀ i, Nonempty (Act i)] (V : StateSpace I Act → StateSpace I Act)
    (v vt : ℝ → StateSpace I Act → StateSpace I Act)
    {ν η β L Hs Ht Hd Hm HM : ℝ}
    (hν : 0 ≤ ν) (hη : 0 < η) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht) (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hsmall : (1/(N : ℝ))*(L*(1/(2*η))) ≤ 1/2)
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
    (x : Strategy I Act N) (hx : IsFeedbackEquilibrium V ν η x) :
    ∀ (k : ℕ) (hk : k ≤ N) (ω : Path I Act N),
      ‖backwardState V ν x k hk ω-v ((k : ℝ)/(N : ℝ)) (forwardState ν x ω k hk)‖ ≤
        Real.exp (2*(L*(1/(2*η))))*
          (consistencyBound (Fintype.card (Coordinate I Act)) ν β (Real.sqrt (Fintype.card I))
            Hs Ht Hd Hm HM*(1/(N : ℝ))^(β/2)) := by
  apply actual_feedback_backward_from_local hN V v ν hη hL
    (consistencyBound_nonneg _ hν (Real.sqrt_nonneg _) hHs hHt hHd hHm hHM)
    hsmall hterminal hgradient x hx
  intro k ω₀
  dsimp only
  let z := forwardState ν x ω₀ k.val (Nat.le_of_lt k.isLt)
  let b := control x ω₀ k
  have hb : ‖b‖ ≤ Real.sqrt (Fintype.card I) := by
    dsimp only [b]
    rw [equilibrium_control_eq_drift V ν hη x hx]
    exact Analysis.feedbackDrift_bound η _
  have he := uniform_one_step_on_grid hN k (observe ω₀ k) v vt z b
    hν hβ hβ1 (Real.sqrt_nonneg _) hHs hHt hHd hHm hHM hb
    hspace hholder hderiv htHolder hfirst hsecond hHessian
  have hP := hpde (k.val/(N : ℝ)) (grid_time_mem hN k.isLt.le) z
  have heq : vt (k.val/(N : ℝ)) z+fderiv ℝ (v (k.val/(N : ℝ))) z b+
      (ν^2/2) • InnerProductSpace.laplacian (v (k.val/(N : ℝ))) z =
      fderiv ℝ (v (k.val/(N : ℝ))) z (b-Analysis.feedbackDrift η (v (k.val/(N : ℝ)) z)) := by
    calc
      _ = (vt (k.val/(N : ℝ)) z+
          fderiv ℝ (v (k.val/(N : ℝ))) z (Analysis.feedbackDrift η (v (k.val/(N : ℝ)) z))+
          (ν^2/2) • InnerProductSpace.laplacian (v (k.val/(N : ℝ))) z) +
          fderiv ℝ (v (k.val/(N : ℝ))) z (b-Analysis.feedbackDrift η (v (k.val/(N : ℝ)) z)) := by
        rw [map_sub]
        abel
      _ = _ := by rw [hP,zero_add]
  rw [heq] at he
  exact he

/-- Actual forward and control comparison once the proved backward bound is
available. The canonical process is explicitly constructed on the same path.
The spatial Lipschitz bound for v is derived from its actual derivative. -/
theorem actual_feedback_forward_from_backward {N : ℕ} (hN : 0 < N)
    [∀ i, Nonempty (Act i)] (V : StateSpace I Act → StateSpace I Act)
    (v : ℝ → StateSpace I Act → StateSpace I Act) (ν : ℝ) {η L K : ℝ}
    (hη : 0 < η) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hspace : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (v t))
    (hgradient : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (v t) z‖ ≤ L)
    (x : Strategy I Act N) (hx : IsFeedbackEquilibrium V ν η x)
    (hback : ∀ (k : ℕ) (hk : k ≤ N) (ω : Path I Act N),
      ‖backwardState V ν x k hk ω-v ((k : ℝ)/(N : ℝ)) (forwardState ν x ω k hk)‖ ≤ K) :
    (∀ (ω : Path I Act N) (k : ℕ) (hk : k ≤ N),
      ‖forwardState ν x ω k hk-canonicalForward ν v (Analysis.feedbackDrift η) ω k‖ ≤
        Real.exp ((1/(2*η))*L)*((1/(2*η))*K)) ∧
    (∀ (k : Fin N) (ω : Path I Act N),
      ‖control x ω k-Analysis.feedbackDrift η
        (v (k.val/(N : ℝ)) (canonicalForward ν v (Analysis.feedbackDrift η) ω k.val))‖ ≤
        (1+((1/(2*η))*L)*Real.exp ((1/(2*η))*L))*((1/(2*η))*K)) := by
  let X := forwardSequence ν x
  let Xhat := fun (k : ℕ) (ω : Path I Act N) => canonicalForward ν v (Analysis.feedbackDrift η) ω k
  let Y := backwardSequence V ν x
  let b := fun (k : Fin N) (ω : Path I Act N) => control x ω k
  let ξ := fun (k : Fin N) (ω : Path I Act N) => noiseVector ν (1/(N : ℝ)) ω k
  have hh : 0 ≤ 1/(N : ℝ) := by positivity
  have hLf : 0 ≤ 1/(2*η) := by positivity
  have hgrid : (N : ℝ)*(1/(N : ℝ)) = 1 := by field_simp
  have hinit (ω : Path I Act N) : X 0 ω = Xhat 0 ω := by
    dsimp only [X,Xhat]
    rw [forwardSequence_eq ν x (Nat.zero_le N) ω,forwardState_zero,canonicalForward_zero]
  have hv (k : ℕ) (hk : k < N) (y z : StateSpace I Act) :
      ‖v (k/(N : ℝ)) y-v (k/(N : ℝ)) z‖ ≤ L*‖y-z‖ := by
    have ht := grid_time_mem hN hk.le
    have hd : Differentiable ℝ (v (k/(N : ℝ))) := (hspace _ ht).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun u _ => hd u) (fun u _ => hgradient _ ht u) (convex_univ)
      (Set.mem_univ z) (Set.mem_univ y)
  have hf (y z : StateSpace I Act) :
      ‖Analysis.feedbackDrift η y-Analysis.feedbackDrift η z‖ ≤ (1/(2*η))*‖y-z‖ := by
    simpa only [dist_eq_norm] using (Analysis.feedbackDrift_lipschitz hη).dist_le_mul y z
  have hresp (k : Fin N) (ω : Path I Act N) :
      ‖b k ω-Analysis.feedbackDrift η (Y k.val ω)‖ ≤ 0 := by
    dsimp only [b,Y]
    rw [backwardSequence_eq V ν x k.isLt.le ω,equilibrium_control_eq_drift V ν hη x hx]
    simp only [sub_self,norm_zero,le_refl]
  have hb (k : Fin N) (ω : Path I Act N) :
      ‖Y k.val ω-v (k.val/(N : ℝ)) (X k.val ω)‖ ≤ K := by
    dsimp only [Y,X]
    rw [backwardSequence_eq V ν x k.isLt.le ω,forwardSequence_eq ν x k.isLt.le ω]
    exact hback k.val k.isLt.le ω
  have hX (k : Fin N) (ω : Path I Act N) :
      X (k.val+1) ω = X k.val ω+(1/(N : ℝ)) • b k ω+ξ k ω := by
    dsimp only [X,b,ξ]
    rw [forwardSequence_eq ν x k.isLt ω,forwardSequence_eq ν x k.isLt.le ω,
      forwardState_succ,noise_step_eq_scaledIncrement]
    rfl
  have hhX (k : Fin N) (ω : Path I Act N) :
      Xhat (k.val+1) ω = Xhat k.val ω+
        (1/(N : ℝ)) • Analysis.feedbackDrift η (v (k.val/(N : ℝ)) (Xhat k.val ω))+ξ k ω :=
    canonicalForward_succ ν v (Analysis.feedbackDrift η) ω k
  have hout := forward_comparison_all_paths X Xhat Y b ξ
    (fun k => v (k/(N : ℝ))) (Analysis.feedbackDrift η)
    hh hL hLf (le_refl 0) hK hgrid hinit hv hf hresp hb hX hhX
  constructor
  · intro ω k hk
    have hs := hout.1 ω k hk
    dsimp only [X,Xhat] at hs
    simpa only [forwardSequence_eq ν x hk ω,zero_add] using hs
  · intro k ω
    simpa only [b,Xhat,zero_add] using hout.2 k ω

/-- Backward, forward and control comparisons for every actual feedback
 equilibrium, with the same explicit analytic inputs and the same path law.
 The displayed K is fixed by the data and N, independently of the strategy. -/
theorem actual_feedback_full_comparison {N : ℕ} (hN : 0 < N)
    [∀ i, Nonempty (Act i)] (V : StateSpace I Act → StateSpace I Act)
    (v vt : ℝ → StateSpace I Act → StateSpace I Act)
    {ν η β L Hs Ht Hd Hm HM : ℝ}
    (hν : 0 ≤ ν) (hη : 0 < η) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht) (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hsmall : (1/(N : ℝ))*(L*(1/(2*η))) ≤ 1/2)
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
    (x : Strategy I Act N) (hx : IsFeedbackEquilibrium V ν η x) :
    let K := Real.exp (2*(L*(1/(2*η))))*
      (consistencyBound (Fintype.card (Coordinate I Act)) ν β (Real.sqrt (Fintype.card I))
        Hs Ht Hd Hm HM*(1/(N : ℝ))^(β/2))
    (∀ (k : ℕ) (hk : k ≤ N) (ω : Path I Act N),
      ‖backwardState V ν x k hk ω-v ((k : ℝ)/(N : ℝ)) (forwardState ν x ω k hk)‖ ≤ K) ∧
    (∀ (ω : Path I Act N) (k : ℕ) (hk : k ≤ N),
      ‖forwardState ν x ω k hk-canonicalForward ν v (Analysis.feedbackDrift η) ω k‖ ≤
        Real.exp ((1/(2*η))*L)*((1/(2*η))*K)) ∧
    (∀ (k : Fin N) (ω : Path I Act N),
      ‖control x ω k-Analysis.feedbackDrift η
        (v (k.val/(N : ℝ)) (canonicalForward ν v (Analysis.feedbackDrift η) ω k.val))‖ ≤
        (1+((1/(2*η))*L)*Real.exp ((1/(2*η))*L))*((1/(2*η))*K)) := by
  dsimp only
  have hK : 0 ≤ Real.exp (2*(L*(1/(2*η))))*
      (consistencyBound (Fintype.card (Coordinate I Act)) ν β (Real.sqrt (Fintype.card I))
        Hs Ht Hd Hm HM*(1/(N : ℝ))^(β/2)) := by
    have hC := consistencyBound_nonneg (Fintype.card (Coordinate I Act)) hν
      (Real.sqrt_nonneg (Fintype.card I)) hHs hHt hHd hHm hHM (β := β)
    positivity
  have hb := actual_feedback_backward_comparison hN V v vt hν hη hβ hβ1 hL
    hHs hHt hHd hHm hHM hsmall hterminal hgradient hspace hholder hderiv htHolder
    hfirst hsecond hHessian hpde x hx
  exact ⟨hb, actual_feedback_forward_from_backward hN V v ν hη hL hK
    hspace hgradient x hx hb⟩

end ActualFeedback

end KM.ConditionalComparison
