import KM.NoisePrior

/-!
# Finite fair-bit noise moments and conditional-expectation identities

All expectations are actual finite sums under `NoisePrior.pathPrior`.
Source: `260908main5.tex`, lines 345–353 and 1670–1700.
No PDE, Taylor estimate, Gaussian limit, or Markov restriction is asserted.
-/

noncomputable section

namespace KM.NoiseMoments

open NoisePrior
open scoped BigOperators

variable {D : Type} [Fintype D]

local instance momentsDDecidableEq : DecidableEq D := Classical.decEq D
local instance momentsPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def sign : Bool → ℝ
  | false => -1
  | true => 1

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

def increment {N : ℕ} (ω : NoisePath D N) (k : Fin N) (d : D) : ℝ := sign (ω k d)

def flipBit {N : ℕ} (k : Fin N) (d : D) (ω : NoisePath D N) : NoisePath D N :=
  fun j e => if j = k ∧ e = d then !(ω j e) else ω j e

omit [Fintype D] in
theorem flipBit_involutive {N : ℕ} (k : Fin N) (d : D) :
    Function.Involutive (flipBit k d : NoisePath D N → NoisePath D N) := by
  intro ω
  funext j e
  by_cases h : j = k ∧ e = d <;> simp [flipBit, h]

def flipEquiv {N : ℕ} (k : Fin N) (d : D) : NoisePath D N ≃ NoisePath D N where
  toFun := flipBit k d
  invFun := flipBit k d
  left_inv := flipBit_involutive k d
  right_inv := flipBit_involutive k d

/-- Changing the next increment does not change any observed past bit. -/
theorem observe_flip_next {N : ℕ} (ω : NoisePath D N) (k : Fin N) (d : D) :
    observe (flipBit k d ω) k = observe ω k := by
  apply congrArg (Sigma.mk k)
  funext j e
  have hne : (⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ : Fin N) ≠ k := by
    intro heq
    have hval := congrArg Fin.val heq
    exact (Nat.ne_of_lt j.isLt) hval
  simp only [flipBit, hne, false_and, ↓reduceIte]

omit [Fintype D] in
theorem flip_increment_same {N : ℕ} (ω : NoisePath D N) (k : Fin N) (d : D) :
    increment (flipBit k d ω) k d = -increment ω k d := by
  simp [increment, flipBit, sign_not]

omit [Fintype D] in
theorem flip_increment_other {N : ℕ} (ω : NoisePath D N) (k : Fin N) {d e : D}
    (he : e ≠ d) : increment (flipBit k d ω) k e = increment ω k e := by
  simp [increment, flipBit, he]

/-- Odd functions of the next fair bit have zero conditional mean on every
actual prefix event. This follows by reindexing the finite path sum. -/
theorem prefix_mean_zero_of_flip_odd {N : ℕ} (t : PrefixType D N) (d : D)
    (f : NoisePath D N → ℝ)
    (hodd : ∀ ω, f (flipBit t.1 d ω) = -f ω) : prefixConditionalMean t f = 0 := by
  let F : NoisePath D N → ℝ := fun ω =>
    if ω ∈ prefixEvent t then pathPrior N ω * f ω else 0
  have hpoint (ω : NoisePath D N) : F (flipBit t.1 d ω) = -F ω := by
    have hevent : flipBit t.1 d ω ∈ prefixEvent t ↔ ω ∈ prefixEvent t := by
      change observe (flipBit t.1 d ω) t.1 = t ↔ observe ω t.1 = t
      rw [observe_flip_next]
    have hmass : pathPrior N (flipBit t.1 d ω) = pathPrior N ω := rfl
    by_cases hω : ω ∈ prefixEvent t
    · simp only [F, if_pos (hevent.mpr hω), if_pos hω, hmass, hodd, mul_neg]
    · simp only [F, if_neg (fun h => hω (hevent.mp h)), if_neg hω, neg_zero]
  have hsum : (∑ ω, F ω) = -(∑ ω, F ω) := by
    calc
      (∑ ω, F ω) = ∑ ω, F (flipBit t.1 d ω) := (flipEquiv t.1 d).sum_comp F |>.symm
      _ = ∑ ω, -F ω := Finset.sum_congr rfl (fun ω _ => hpoint ω)
      _ = _ := Finset.sum_neg_distrib (fun ω => F ω)
  have hz : (∑ ω, F ω) = 0 := by linarith
  unfold prefixConditionalMean
  change (∑ ω, F ω) / _ = 0
  rw [hz, zero_div]

theorem prefix_mean_const {N : ℕ} (t : PrefixType D N) (c : ℝ) :
    prefixConditionalMean t (fun _ => c) = c := by
  have hmass := prefixEvent_positive t
  unfold prefixConditionalMean
  have hnum : (∑ ω, if ω ∈ prefixEvent t then pathPrior N ω * c else 0) =
      c * (pathPrior N).eventMass (prefixEvent t) := by
    unfold DiscreteProb.eventMass
    rw [tsum_fintype, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs <;> ring
  rw [hnum]
  exact mul_div_cancel_right₀ c hmass.ne'

theorem prefix_mean_mul_const {N : ℕ} (t : PrefixType D N) (c : ℝ)
    (f : NoisePath D N → ℝ) :
    prefixConditionalMean t (fun ω => c * f ω) = c * prefixConditionalMean t f := by
  unfold prefixConditionalMean
  have hpoint (ω : NoisePath D N) :
      (if ω ∈ prefixEvent t then pathPrior N ω * (c * f ω) else 0) =
        c * (if ω ∈ prefixEvent t then pathPrior N ω * f ω else 0) := by
    split_ifs <;> ring
  simp_rw [hpoint]
  rw [← Finset.mul_sum]
  ring

theorem next_increment_conditional_mean {N : ℕ} (t : PrefixType D N) (d : D) :
    prefixConditionalMean t (fun ω => increment ω t.1 d) = 0 := by
  apply prefix_mean_zero_of_flip_odd t d
  intro ω
  exact flip_increment_same ω t.1 d

/-- The full conditional covariance matrix is the identity. Mean zero is
proved separately above, so this second-moment formula is also covariance. -/
theorem next_increment_conditional_covariance {N : ℕ} (t : PrefixType D N) (d e : D) :
    prefixConditionalMean t (fun ω => increment ω t.1 d * increment ω t.1 e) =
      if d = e then 1 else 0 := by
  by_cases hde : d = e
  · subst e
    have heq : (fun ω : NoisePath D N => increment ω t.1 d * increment ω t.1 d) =
        fun _ => (1 : ℝ) := by
      funext ω
      simpa only [increment, pow_two] using sign_sq (ω t.1 d)
    rw [heq, prefix_mean_const]
    simp
  · rw [if_neg hde]
    apply prefix_mean_zero_of_flip_odd t d
    intro ω
    rw [flip_increment_same, flip_increment_other ω t.1 (Ne.symm hde)]
    ring

theorem increment_norm_sq {N : ℕ} (ω : NoisePath D N) (k : Fin N) :
    ‖(WithLp.toLp 2 (increment ω k) : EuclideanSpace ℝ D)‖ ^ 2 = Fintype.card D := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  change (∑ d, sign (ω k d) ^ 2) = _
  simp only [sign_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem increment_norm {N : ℕ} (ω : NoisePath D N) (k : Fin N) :
    ‖(WithLp.toLp 2 (increment ω k) : EuclideanSpace ℝ D)‖ = Real.sqrt (Fintype.card D) := by
  calc
    _ = Real.sqrt (‖(WithLp.toLp 2 (increment ω k) : EuclideanSpace ℝ D)‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := congrArg Real.sqrt (increment_norm_sq ω k)

theorem next_increment_conditional_norm_sq {N : ℕ} (t : PrefixType D N) :
    prefixConditionalMean t
      (fun ω => ‖(WithLp.toLp 2 (increment ω t.1) : EuclideanSpace ℝ D)‖ ^ 2) =
        Fintype.card D := by
  simp_rw [increment_norm_sq]
  exact prefix_mean_const t _

def scaledIncrement {N : ℕ} (ν h : ℝ) (ω : NoisePath D N) (k : Fin N) (d : D) : ℝ :=
  ν * Real.sqrt h * increment ω k d

theorem scaled_next_increment_mean {N : ℕ} (t : PrefixType D N) (ν h : ℝ) (d : D) :
    prefixConditionalMean t (fun ω => scaledIncrement ν h ω t.1 d) = 0 := by
  change prefixConditionalMean t (fun ω => (ν * Real.sqrt h) * increment ω t.1 d) = 0
  rw [prefix_mean_mul_const, next_increment_conditional_mean, mul_zero]

/-- The source's ν√h-scaled next innovation has conditional covariance ν²h I. -/
theorem scaled_next_increment_covariance {N : ℕ} (t : PrefixType D N)
    (ν h : ℝ) (hh : 0 ≤ h) (d e : D) :
    prefixConditionalMean t
      (fun ω => scaledIncrement ν h ω t.1 d * scaledIncrement ν h ω t.1 e) =
        ν ^ 2 * h * (if d = e then 1 else 0) := by
  have heq : (fun ω : NoisePath D N => scaledIncrement ν h ω t.1 d * scaledIncrement ν h ω t.1 e) =
      fun ω => (ν ^ 2 * h) * (increment ω t.1 d * increment ω t.1 e) := by
    funext ω
    unfold scaledIncrement
    calc
      _ = (ν ^ 2 * (Real.sqrt h) ^ 2) * (increment ω t.1 d * increment ω t.1 e) := by ring
      _ = _ := by rw [Real.sq_sqrt hh]
  rw [heq, prefix_mean_mul_const, next_increment_conditional_covariance]

theorem scaled_increment_norm_sq {N : ℕ} (ν h : ℝ) (hh : 0 ≤ h)
    (ω : NoisePath D N) (k : Fin N) :
    ‖(WithLp.toLp 2 (scaledIncrement ν h ω k) : EuclideanSpace ℝ D)‖ ^ 2 =
      ν ^ 2 * h * Fintype.card D := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ d, ‖ν * Real.sqrt h * increment ω k d‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hh, increment, sign_sq, mul_one]
  simp [mul_comm]

theorem scaled_next_increment_conditional_norm_sq {N : ℕ} (t : PrefixType D N)
    (ν h : ℝ) (hh : 0 ≤ h) :
    prefixConditionalMean t (fun ω =>
      ‖(WithLp.toLp 2 (scaledIncrement ν h ω t.1) : EuclideanSpace ℝ D)‖ ^ 2) =
      ν ^ 2 * h * Fintype.card D := by
  simp_rw [scaled_increment_norm_sq ν h hh]
  exact prefix_mean_const t _

/-! The following finite conditional-expectation algebra is independent of a
state representation and applies to every function of the whole observed past. -/

section FiniteConditional

variable {Ω T S : Type} [Fintype Ω] [Fintype T] [Fintype S]

/-- Conditional expectation on the finite observation class `t`. -/
def conditionalValue (p : DiscreteProb Ω) (obs : Ω → T) (z : Ω → ℝ) (t : T) : ℝ :=
  pushMass (fun ω => p ω * z ω) obs t / pushMass p.mass obs t

omit [Fintype T] in
theorem pushMass_positive_of_preimage (p : DiscreteProb Ω) (obs : Ω → T)
    (t : T) (ω : Ω) (hobs : obs ω = t) (hp : 0 < p ω) :
    0 < pushMass p.mass obs t := by
  have hpoint : p ω ≤ pushMass p.mass obs t := by
    unfold pushMass
    calc
      p ω = (if obs ω = t then p ω else 0) := by rw [if_pos hobs]
      _ ≤ _ := Finset.single_le_sum (f := fun j : Ω => if obs j = t then p j else 0)
        (fun j _ => by dsimp only; split_ifs; exact p.nonneg j; exact le_rfl) (Finset.mem_univ ω)
  exact lt_of_lt_of_le hp hpoint

/-- The defining testing identity for conditional expectation, proved by
partitioning an actual finite sum. `u` is an arbitrary observation-measurable test. -/
theorem weighted_conditional_identity (p : DiscreteProb Ω) (obs : Ω → T)
    (hm : ∀ t, 0 < pushMass p.mass obs t) (z : Ω → ℝ) (u : T → ℝ) :
    (∑ ω, p ω * (conditionalValue p obs z (obs ω) * u (obs ω))) =
      ∑ ω, p ω * z ω * u (obs ω) := by
  calc
    _ = ∑ t, pushMass p.mass obs t * (conditionalValue p obs z t * u t) :=
      (pushMass_sum p.mass obs (fun t => conditionalValue p obs z t * u t)).symm
    _ = ∑ t, pushMass (fun ω => p ω * z ω) obs t * u t := by
      apply Finset.sum_congr rfl
      intro t _
      unfold conditionalValue
      field_simp [(hm t).ne']
    _ = _ := pushMass_sum (fun ω => p ω * z ω) obs u

/-- Conditional residuals are orthogonal to every function of the observation. -/
theorem conditional_residual_orthogonal (p : DiscreteProb Ω) (obs : Ω → T)
    (hm : ∀ t, 0 < pushMass p.mass obs t) (z : Ω → ℝ) (u : T → ℝ) :
    (∑ ω, p ω * ((z ω - conditionalValue p obs z (obs ω)) * u (obs ω))) = 0 := by
  have heq (ω : Ω) :
      p ω * ((z ω - conditionalValue p obs z (obs ω)) * u (obs ω)) =
        p ω * z ω * u (obs ω) - p ω * (conditionalValue p obs z (obs ω) * u (obs ω)) := by ring
  simp_rw [heq]
  rw [Finset.sum_sub_distrib, weighted_conditional_identity p obs hm z u, sub_self]

theorem pushMass_id (w : Ω → ℝ) (ω : Ω) : pushMass w id ω = w ω := by
  unfold pushMass
  calc
    _ = ∑ v, if v = ω then w ω else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = ω
      · subst v; simp
      · simp [hv]
    _ = _ := by simp

omit [Fintype T] in
theorem pushMass_indicator (w : Ω → ℝ) (obs : Ω → T) (t : T) :
    pushMass w obs t = ∑ ω, w ω * (if obs ω = t then 1 else 0) := by
  unfold pushMass
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp

/-- Tower identity whenever the coarse observation is a function of the fine
observation. No property of a Markov state or control appears. -/
theorem conditional_tower (p : DiscreteProb Ω) (fine : Ω → T) (coarsen : T → S)
    (hm : ∀ t, 0 < pushMass p.mass fine t) (z : Ω → ℝ) (s : S) :
    conditionalValue p (coarsen ∘ fine)
      (fun ω => conditionalValue p fine z (fine ω)) s =
        conditionalValue p (coarsen ∘ fine) z s := by
  unfold conditionalValue
  congr 1
  calc
    _ = ∑ ω, p ω * (conditionalValue p fine z (fine ω) *
        (if coarsen (fine ω) = s then 1 else 0)) := by
      rw [pushMass_indicator]
      apply Finset.sum_congr rfl
      intro ω _
      simp only [Function.comp_apply, conditionalValue]
      ring
    _ = ∑ ω, p ω * z ω * (if coarsen (fine ω) = s then 1 else 0) :=
      weighted_conditional_identity p fine hm z (fun t => if coarsen t = s then 1 else 0)
    _ = _ := (pushMass_indicator (fun ω => p ω * z ω) (coarsen ∘ fine) s).symm

/-- Finite conditional expectation is a contraction for uniform scalar bounds.
This is the exact elementary operator inequality used at source line 1695. -/
theorem conditional_contraction (p : DiscreteProb Ω) (obs : Ω → T) (t : T)
    (hm : 0 < pushMass p.mass obs t) (z : Ω → ℝ) (M : ℝ)
    (hz : ∀ ω, |z ω| ≤ M) : |conditionalValue p obs z t| ≤ M := by
  have hnum : |pushMass (fun ω => p ω * z ω) obs t| ≤ pushMass p.mass obs t * M := by
    unfold pushMass
    calc
      _ ≤ ∑ ω, |if obs ω = t then p ω * z ω else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω, (if obs ω = t then p ω else 0) * M := by
        apply Finset.sum_le_sum
        intro ω _
        by_cases hω : obs ω = t
        · simp only [if_pos hω, abs_mul, abs_of_nonneg (p.nonneg ω)]
          exact mul_le_mul_of_nonneg_left (hz ω) (p.nonneg ω)
        · simp [hω]
      _ = _ := (Finset.sum_mul ..).symm
  unfold conditionalValue
  rw [abs_div, abs_of_pos hm]
  exact (div_le_iff₀ hm).mpr (by simpa only [mul_comm] using hnum)

end FiniteConditional

/-- A history of any length from zero through the terminal date N. -/
abbrev History (D : Type) (k : ℕ) := Fin k → D → Bool

def history {N : ℕ} (k : ℕ) (hk : k ≤ N) (ω : NoisePath D N) : History D k :=
  fun j => ω ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

def truncateHistory {k l : ℕ} (hkl : k ≤ l) (hist : History D l) : History D k :=
  fun j => hist ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkl⟩

omit [Fintype D] in
theorem history_reachable {N : ℕ} (k : ℕ) (hk : k ≤ N) (hist : History D k) :
    ∃ ω : NoisePath D N, history k hk ω = hist := by
  refine ⟨fun j => if h : j.val < k then hist ⟨j.val, h⟩ else fun _ => false, ?_⟩
  funext j d
  simp [history, j.isLt]

theorem history_mass_positive {N : ℕ} (k : ℕ) (hk : k ≤ N) (hist : History D k) :
    0 < pushMass (pathPrior N (D := D)).mass (history k hk) hist := by
  obtain ⟨ω, hω⟩ := history_reachable k hk hist
  exact pushMass_positive_of_preimage (pathPrior N) (history k hk) hist ω hω
    (uniformWeight_positive _ ⟨fun _ _ => false⟩ ω)

omit [Fintype D] in
theorem history_refinement {N k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N) :
    (history k (hkl.trans hl) : NoisePath D N → History D k) =
      truncateHistory hkl ∘ history l hl := by
  rfl

/-- The conditional process for every finite prefix, including the terminal one. -/
def prefixExpectation {N : ℕ} (k : ℕ) (hk : k ≤ N) (z : NoisePath D N → ℝ)
    (ω : NoisePath D N) : ℝ := conditionalValue (pathPrior N) (history k hk) z (history k hk ω)

theorem prefix_testing_identity {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (z : NoisePath D N → ℝ) (u : History D k → ℝ) :
    (∑ ω, pathPrior N ω * (prefixExpectation k hk z ω * u (history k hk ω))) =
      ∑ ω, pathPrior N ω * z ω * u (history k hk ω) :=
  weighted_conditional_identity (pathPrior N) (history k hk) (history_mass_positive k hk) z u

/-- Orthogonality to every function of the complete prefix, not just a Markov state. -/
theorem prefix_residual_orthogonal {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (z : NoisePath D N → ℝ) (u : History D k → ℝ) :
    (∑ ω, pathPrior N ω * ((z ω - prefixExpectation k hk z ω) * u (history k hk ω))) = 0 :=
  conditional_residual_orthogonal (pathPrior N) (history k hk) (history_mass_positive k hk) z u

/-- The full tower property for all 0 ≤ k ≤ l ≤ N, on every noise path. -/
theorem prefix_tower {N k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N)
    (z : NoisePath D N → ℝ) (ω : NoisePath D N) :
    prefixExpectation k (hkl.trans hl) (prefixExpectation l hl z) ω =
      prefixExpectation k (hkl.trans hl) z ω := by
  unfold prefixExpectation
  rw [history_refinement hkl hl]
  exact conditional_tower (pathPrior N) (history l hl) (truncateHistory hkl)
    (history_mass_positive l hl) z _

/-- Agreement with the actual positive-prefix quotient used in `NoisePrior`. -/
theorem prefixExpectation_eq_prefixConditionalMean {N : ℕ} (k : Fin N)
    (z : NoisePath D N → ℝ) (ω : NoisePath D N) :
    prefixExpectation k.val (Nat.le_of_lt k.isLt) z ω =
      prefixConditionalMean (observe ω k) z := by
  have hevent (v : NoisePath D N) :
      v ∈ prefixEvent (observe ω k) ↔
        history k.val (Nat.le_of_lt k.isLt) v = history k.val (Nat.le_of_lt k.isLt) ω := by
    simp only [prefixEvent, Set.mem_setOf_eq, observe, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rfl
  unfold prefixExpectation conditionalValue prefixConditionalMean DiscreteProb.eventMass
  rw [tsum_fintype]
  unfold pushMass
  simp_rw [hevent]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : history k.val (Nat.le_of_lt k.isLt) v =
      history k.val (Nat.le_of_lt k.isLt) ω <;> simp [hv]

theorem prefix_next_increment_mean {N : ℕ} (k : Fin N) (d : D) (ω : NoisePath D N) :
    prefixExpectation k.val (Nat.le_of_lt k.isLt) (fun v => increment v k d) ω = 0 := by
  rw [prefixExpectation_eq_prefixConditionalMean]
  exact next_increment_conditional_mean (observe ω k) d

/-- Every scalar function of the entire past is orthogonal to the next noise
coordinate; this includes arbitrary adapted controls and history-dependent tests. -/
theorem adapted_increment_orthogonal {N : ℕ} (k : Fin N) (d : D)
    (u : History D k.val → ℝ) :
    (∑ ω, pathPrior N ω * increment ω k d * u (history k.val (Nat.le_of_lt k.isLt) ω)) = 0 := by
  have htest := prefix_testing_identity k.val (Nat.le_of_lt k.isLt)
    (fun ω : NoisePath D N => increment ω k d) u
  simp_rw [prefix_next_increment_mean, zero_mul, mul_zero, Finset.sum_const_zero] at htest
  exact htest.symm

theorem adapted_scaled_increment_orthogonal {N : ℕ} (k : Fin N) (d : D)
    (u : History D k.val → ℝ) (ν h : ℝ) :
    (∑ ω, pathPrior N ω * scaledIncrement ν h ω k d *
      u (history k.val (Nat.le_of_lt k.isLt) ω)) = 0 := by
  have heq (ω : NoisePath D N) : pathPrior N ω * scaledIncrement ν h ω k d *
      u (history k.val (Nat.le_of_lt k.isLt) ω) =
        (ν * Real.sqrt h) * (pathPrior N ω * increment ω k d *
          u (history k.val (Nat.le_of_lt k.isLt) ω)) := by unfold scaledIncrement; ring
  simp_rw [heq]
  rw [← Finset.mul_sum, adapted_increment_orthogonal, mul_zero]

theorem prefix_terminal {N : ℕ} (z : NoisePath D N → ℝ) (ω : NoisePath D N) :
    prefixExpectation N le_rfl z ω = z ω := by
  have hpos : 0 < pathPrior N ω := uniformWeight_positive _ ⟨fun _ _ => false⟩ ω
  have hid : (history N le_rfl : NoisePath D N → History D N) = id := rfl
  unfold prefixExpectation conditionalValue
  rw [hid]
  simp only [id_eq, pushMass_id]
  exact mul_div_cancel_left₀ _ hpos.ne'

theorem prefix_contraction {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (z : NoisePath D N → ℝ) (M : ℝ) (hz : ∀ ω, |z ω| ≤ M) (ω : NoisePath D N) :
    |prefixExpectation k hk z ω| ≤ M :=
  conditional_contraction (pathPrior N) (history k hk) _ (history_mass_positive k hk _) z M hz

/-- Unconditional expectation under the fixed fair-bit path law. -/
def expectation {N : ℕ} (z : NoisePath D N → ℝ) : ℝ := ∑ ω, pathPrior N ω * z ω

theorem expectation_const {N : ℕ} (c : ℝ) :
    expectation (D := D) (N := N) (fun _ => c) = c := by
  unfold expectation
  rw [← Finset.sum_mul, DiscreteProb.finite_total, one_mul]

theorem expectation_mul_const {N : ℕ} (c : ℝ) (z : NoisePath D N → ℝ) :
    expectation (fun ω => c * z ω) = c * expectation z := by
  unfold expectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expectation_sum {N : ℕ} {J : Type} [Fintype J] (z : J → NoisePath D N → ℝ) :
    expectation (fun ω => ∑ j, z j ω) = ∑ j, expectation (z j) := by
  unfold expectation
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem expectation_zero_of_flip_odd {N : ℕ} (k : Fin N) (d : D)
    (z : NoisePath D N → ℝ) (hodd : ∀ ω, z (flipBit k d ω) = -z ω) :
    expectation z = 0 := by
  have hneg : expectation z = -expectation z := by
    unfold expectation
    calc
      _ = ∑ ω, pathPrior N (flipBit k d ω) * z (flipBit k d ω) :=
        ((flipEquiv k d).sum_comp (fun ω => pathPrior N ω * z ω)).symm
      _ = ∑ ω, -(pathPrior N ω * z ω) := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [hodd]
        have hmass : pathPrior N (flipBit k d ω) = pathPrior N ω := rfl
        rw [hmass, mul_neg]
      _ = _ := Finset.sum_neg_distrib _
  linarith

theorem increment_mean {N : ℕ} (k : Fin N) (d : D) :
    expectation (fun ω => increment ω k d) = 0 :=
  expectation_zero_of_flip_odd k d _ (fun ω => flip_increment_same ω k d)

theorem increment_cross_moment {N : ℕ} (k l : Fin N) (d e : D) :
    expectation (fun ω => increment ω k d * increment ω l e) =
      if k = l ∧ d = e then 1 else 0 := by
  by_cases h : k = l ∧ d = e
  · obtain ⟨rfl, rfl⟩ := h
    have hz : (fun ω : NoisePath D N => increment ω k d * increment ω k d) = fun _ => (1 : ℝ) := by
      funext ω
      simpa only [increment, pow_two] using sign_sq (ω k d)
    rw [hz, expectation_const]
    simp
  · rw [if_neg h]
    apply expectation_zero_of_flip_odd k d
    intro ω
    rw [flip_increment_same]
    have hrev : ¬(l = k ∧ e = d) := fun heq => h ⟨heq.1.symm, heq.2.symm⟩
    have hother : increment (flipBit k d ω) l e = increment ω l e := by
      simp [increment, flipBit, hrev]
    rw [hother]
    ring

theorem increment_second_moment {N : ℕ} (k : Fin N) :
    expectation (fun ω : NoisePath D N =>
      ‖(WithLp.toLp 2 (increment ω k) : EuclideanSpace ℝ D)‖ ^ 2) = Fintype.card D := by
  simp_rw [increment_norm_sq]
  exact expectation_const _

theorem sum_increment_coordinate_second_moment {N : ℕ} (d : D) :
    expectation (fun ω : NoisePath D N => (∑ k : Fin N, increment ω k d) ^ 2) = N := by
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [expectation_sum]
  simp_rw [expectation_sum, increment_cross_moment]
  simp

/-- The terminal normalized random walk in manuscript lines 347–353. -/
def terminalWalk {N : ℕ} (ω : NoisePath D N) : EuclideanSpace ℝ D :=
  WithLp.toLp 2 (fun d => (1 / Real.sqrt (N : ℝ)) * ∑ k : Fin N, increment ω k d)

/-- The exact terminal second-moment normalization E ‖W_N‖² = d. -/
theorem terminalWalk_second_moment {N : ℕ} (hN : 0 < N) :
    expectation (fun ω : NoisePath D N => ‖terminalWalk ω‖ ^ 2) = Fintype.card D := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcoefficient : (1 / Real.sqrt (N : ℝ)) ^ 2 * (N : ℝ) = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt hNr.le]
    exact one_div_mul_cancel hNr.ne'
  have hpoint (ω : NoisePath D N) : ‖terminalWalk ω‖ ^ 2 =
      ∑ d, (1 / Real.sqrt (N : ℝ)) ^ 2 * (∑ k : Fin N, increment ω k d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro d _
    change ‖(1 / Real.sqrt (N : ℝ)) * ∑ k : Fin N, increment ω k d‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
  simp_rw [hpoint]
  rw [expectation_sum]
  simp_rw [expectation_mul_const, sum_increment_coordinate_second_moment, hcoefficient]
  simp

end KM.NoiseMoments
