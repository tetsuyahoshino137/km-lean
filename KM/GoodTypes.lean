import KM.NoiseMoments

/-!
# Strategy-independent good prefix types under the actual finite prior

Source: `260908main5.tex`, lines 554–625 and 926–934.
The probability estimates are proved from the actual finite path/date prior,
without assuming a bad-mass bound or any PDE/strategy-dependent object.
-/

noncomputable section
namespace KM.GoodTypes

open NoisePrior NoiseMoments
open scoped BigOperators

local instance goodTypesPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

section FiniteProbability
variable {Ω : Type} [Fintype Ω]

/-- Weighted Cauchy–Schwarz with probability weights, written without auxiliary roots. -/
theorem expectation_sq_le_second_moment (p : DiscreteProb Ω) (z : Ω → ℝ) :
    (∑ ω, p ω * z ω) ^ 2 ≤ ∑ ω, p ω * (z ω) ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (r := fun ω => p ω * z ω) (f := p.mass) (g := fun ω => p ω * z ω ^ 2)
    (fun ω _ => p.nonneg ω) (fun ω _ => mul_nonneg (p.nonneg ω) (sq_nonneg _))
    (fun ω _ => by ring)
  simpa only [p.finite_total, one_mul] using h

/-- The finite Markov bound, obtained by a pointwise indicator inequality. -/
theorem finite_markov (p : DiscreteProb Ω) (z : Ω → ℝ) (hz : ∀ ω, 0 ≤ z ω)
    (s : ℝ) (hs : 0 < s) :
    p.eventMass {ω | s < z ω} ≤ (∑ ω, p ω * z ω) / s := by
  apply (le_div_iff₀ hs).mpr
  unfold DiscreteProb.eventMass
  rw [tsum_fintype, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hω : s < z ω
  · simp only [Set.mem_setOf_eq, if_pos hω]
    exact mul_le_mul_of_nonneg_left hω.le (p.nonneg ω)
  · simp only [Set.mem_setOf_eq, if_neg hω, zero_mul]
    exact mul_nonneg (p.nonneg ω) (hz ω)

/-- Complement mass for the actual finite probability distribution. -/
theorem finite_complement_mass (p : DiscreteProb Ω) (S : Set Ω) :
    p.eventMass Sᶜ = 1 - p.eventMass S := by
  have hadd : p.eventMass S + p.eventMass Sᶜ = 1 := by
    unfold DiscreteProb.eventMass
    rw [tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
    calc
      _ = ∑ ω, p ω := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases hω : ω ∈ S <;> simp [hω]
      _ = 1 := p.finite_total
  linarith

/-- A finite union bound for a family of bad events. -/
theorem finite_union_bound {I : Type} [Fintype I] (p : DiscreteProb Ω) (S : I → Set Ω) :
    p.eventMass {ω | ∃ i, ω ∈ S i} ≤ ∑ i, p.eventMass (S i) := by
  unfold DiscreteProb.eventMass
  simp only [tsum_fintype]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hω : ∃ i, ω ∈ S i
  · obtain ⟨i, hi⟩ := hω
    simp only [Set.mem_setOf_eq, if_pos (show ∃ i, ω ∈ S i from ⟨i, hi⟩)]
    calc
      p ω = (if ω ∈ S i then p ω else 0) := by rw [if_pos hi]
      _ ≤ _ := Finset.single_le_sum (f := fun j => if ω ∈ S j then p ω else 0)
        (fun j _ => by dsimp only; split_ifs; exact p.nonneg ω; exact le_rfl) (Finset.mem_univ i)
  · simp only [Set.mem_setOf_eq, if_neg hω]
    exact Finset.sum_nonneg (fun i _ => by split_ifs; exact p.nonneg ω; exact le_rfl)

end FiniteProbability

variable {I D : Type} [Fintype I] [Fintype D]
local instance goodTypesIDecidableEq : DecidableEq I := Classical.decEq I
local instance goodTypesDDecidableEq : DecidableEq D := Classical.decEq D

/-- E‖W_N‖ ≤ √d, with the precise normalized walk already constructed. -/
theorem terminalWalk_first_moment {N : ℕ} (hN : 0 < N) :
    expectation (fun ω : NoisePath D N => ‖terminalWalk ω‖) ≤ Real.sqrt (Fintype.card D) := by
  have hsq := expectation_sq_le_second_moment (pathPrior N)
    (fun ω : NoisePath D N => ‖terminalWalk ω‖)
  change expectation (fun ω : NoisePath D N => ‖terminalWalk ω‖) ^ 2 ≤
    expectation (fun ω : NoisePath D N => ‖terminalWalk ω‖ ^ 2) at hsq
  rw [terminalWalk_second_moment hN] at hsq
  have hroot := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card D))
  have hrootNonneg := Real.sqrt_nonneg (Fintype.card D : ℝ)
  nlinarith

/-- The common strategy-independent pathwise envelope Lν‖W_N‖. -/
def noiseBound {N : ℕ} (L ν : ℝ) (ω : NoisePath D N) : ℝ := L * ν * ‖terminalWalk ω‖

/-- Goodness depends only on date and observed prefix; there is no strategy argument. -/
def goodSet {N : ℕ} (L ν s : ℝ) : Set (PrefixType D N) :=
  {t | prefixConditionalMean t (noiseBound L ν) ≤ s}

def allGood {N : ℕ} (L ν s : ℝ) : Set (I → PrefixType D N) :=
  {t | ∀ i, t i ∈ goodSet L ν s}

theorem noiseBound_nonneg {N : ℕ} (L ν : ℝ) (hL : 0 ≤ L) (hν : 0 ≤ ν)
    (ω : NoisePath D N) : 0 ≤ noiseBound L ν ω :=
  mul_nonneg (mul_nonneg hL hν) (norm_nonneg _)

theorem noiseBound_expectation_le {N : ℕ} (hN : 0 < N) (L ν : ℝ)
    (hL : 0 ≤ L) (hν : 0 ≤ ν) :
    expectation (noiseBound (D := D) (N := N) L ν) ≤ L * ν * Real.sqrt (Fintype.card D) := by
  change expectation (fun ω : NoisePath D N => (L * ν) * ‖terminalWalk ω‖) ≤ _
  rw [expectation_mul_const]
  exact mul_le_mul_of_nonneg_left (terminalWalk_first_moment hN) (mul_nonneg hL hν)

theorem prefixConditionalMean_nonneg {N : ℕ} (t : PrefixType D N)
    (z : NoisePath D N → ℝ) (hz : ∀ ω, 0 ≤ z ω) : 0 ≤ prefixConditionalMean t z := by
  unfold prefixConditionalMean
  apply div_nonneg _ (prefixEvent_positive t).le
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact mul_nonneg ((pathPrior N).nonneg ω) (hz ω)
  · exact le_rfl

/-- Tower/testing identity averaged under the actual path law at each fixed date. -/
theorem prefixConditionalMean_average {N : ℕ} (k : Fin N) (z : NoisePath D N → ℝ) :
    expectation (fun ω => prefixConditionalMean (observe ω k) z) = expectation z := by
  have htest := prefix_testing_identity k.val (Nat.le_of_lt k.isLt) z (fun _ => 1)
  simp only [mul_one, prefixExpectation_eq_prefixConditionalMean] at htest
  exact htest

/-- Markov's inequality at every date, before averaging the independent dates. -/
theorem fixed_date_bad_mass_le {N : ℕ} (hN : 0 < N) (k : Fin N)
    (L ν s : ℝ) (hL : 0 ≤ L) (hν : 0 ≤ ν) (hs : 0 < s) :
    (pathPrior N).eventMass {ω : NoisePath D N | observe ω k ∉ goodSet L ν s} ≤
      L * ν * Real.sqrt (Fintype.card D) / s := by
  have hmarkov := finite_markov (pathPrior N)
    (fun ω : NoisePath D N => prefixConditionalMean (observe ω k) (noiseBound L ν))
    (fun ω => prefixConditionalMean_nonneg _ _ (noiseBound_nonneg L ν hL hν)) s hs
  have hevent : {ω : NoisePath D N | observe ω k ∉ goodSet L ν s} =
      {ω | s < prefixConditionalMean (observe ω k) (noiseBound L ν)} := by
    ext ω
    simp [goodSet]
  rw [hevent]
  calc
    _ ≤ _ := hmarkov
    _ = expectation (noiseBound (D := D) (N := N) L ν) / s := by
      rw [← expectation, prefixConditionalMean_average]
    _ ≤ _ := div_le_div_of_nonneg_right (noiseBound_expectation_le hN L ν hL hν) hs.le

/-- The marginal expectation under P_N is the exact uniform average of the
fixed-date path expectations. All other independent dates are summed out. -/
theorem prior_coordinate_expectation {N : ℕ} (hN : 0 < N) (i : I)
    (f : PrefixType D N → ℝ) :
    (∑ t, prior N hN t * f (t i)) =
      ∑ ω : NoisePath D N, pathPrior N ω * ∑ k : Fin N, dateWeight N k * f (observe ω k) := by
  let x : I → PrefixType D N → ℝ := fun j t => if j = i then f t else 1
  have hprod (t : I → PrefixType D N) : (∏ j, x j (t j)) = f (t i) := by
    simp [x]
  have havg (ω : NoisePath D N) : (∏ j, ∑ k : Fin N, dateWeight N k * x j (observe ω k)) =
      ∑ k : Fin N, dateWeight N k * f (observe ω k) := by
    have hpoint (j : I) : (∑ k : Fin N, dateWeight N k * x j (observe ω k)) =
        if j = i then (∑ k : Fin N, dateWeight N k * f (observe ω k)) else 1 := by
      by_cases hj : j = i
      · simp [x, hj]
      · simp only [x, if_neg hj, mul_one]
        exact (uniformDateWeight_isProbability hN).2
    simp_rw [hpoint]
    simp
  have h := prior_joint_action_identity hN x
  simpa only [hprod, havg] using h

/-- Exact marginal event formula, including the shared-path correlation.
The formula integrates one player's event, without asserting independent types. -/
theorem prior_coordinate_eventMass {N : ℕ} (hN : 0 < N) (i : I)
    (S : Set (PrefixType D N)) :
    (prior N hN).eventMass {t : I → PrefixType D N | t i ∈ S} =
      ∑ k : Fin N, dateWeight N k *
        (pathPrior N).eventMass {ω : NoisePath D N | observe ω k ∈ S} := by
  have h := prior_coordinate_expectation hN i (fun t => if t ∈ S then 1 else 0)
  unfold DiscreteProb.eventMass
  simp only [tsum_fintype, Set.mem_setOf_eq]
  calc
    _ = ∑ ω : NoisePath D N, pathPrior N ω *
        ∑ k : Fin N, dateWeight N k * (if observe ω k ∈ S then 1 else 0) := by
      simpa only [mul_ite, mul_one, mul_zero] using h
    _ = ∑ k : Fin N, ∑ ω : NoisePath D N,
        pathPrior N ω * (dateWeight N k * (if observe ω k ∈ S then 1 else 0)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hω : observe ω k ∈ S <;> simp [hω, mul_comm]

/-- Each player's bad-type probability obeys the same date-uniform bound. -/
theorem player_bad_mass_le {N : ℕ} (hN : 0 < N) (i : I)
    (L ν s : ℝ) (hL : 0 ≤ L) (hν : 0 ≤ ν) (hs : 0 < s) :
    (prior N hN).eventMass {t : I → PrefixType D N | t i ∉ goodSet L ν s} ≤
      L * ν * Real.sqrt (Fintype.card D) / s := by
  rw [show {t : I → PrefixType D N | t i ∉ goodSet L ν s} =
      {t : I → PrefixType D N | t i ∈ (goodSet L ν s)ᶜ} from rfl,
    prior_coordinate_eventMass hN i (goodSet L ν s)ᶜ]
  calc
    _ ≤ ∑ k : Fin N, dateWeight N k * (L * ν * Real.sqrt (Fintype.card D) / s) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (fixed_date_bad_mass_le hN k L ν s hL hν hs)
        (by unfold dateWeight; positivity)
    _ = _ := by
      rw [← Finset.sum_mul]
      have hsum : (∑ k : Fin N, dateWeight N k) = 1 := (uniformDateWeight_isProbability hN).2
      rw [hsum, one_mul]

/-- The manuscript's n-player bad-mass estimate, proved for the actual P_N. -/
theorem allGood_complement_mass_le {N : ℕ} (hN : 0 < N)
    (L ν s : ℝ) (hL : 0 ≤ L) (hν : 0 ≤ ν) (hs : 0 < s) :
    (prior N hN).eventMass (allGood (I := I) (D := D) L ν s)ᶜ ≤
      (Fintype.card I : ℝ) * L * ν * Real.sqrt (Fintype.card D) / s := by
  have hset : (allGood (I := I) (D := D) (N := N) L ν s)ᶜ =
      {t | ∃ i : I, t i ∉ goodSet L ν s} := by
    ext t
    simp [allGood]
  rw [hset]
  calc
    _ ≤ ∑ i : I, (prior N hN).eventMass {t : I → PrefixType D N | t i ∉ goodSet L ν s} :=
      finite_union_bound (prior N hN) (fun i => {t | t i ∉ goodSet L ν s})
    _ ≤ ∑ _i : I, L * ν * Real.sqrt (Fintype.card D) / s :=
      Finset.sum_le_sum (fun i _ => player_bad_mass_le hN i L ν s hL hν hs)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- One fixed good set, independent of strategies and uniform in N, has mass
at least 1 − nLν√d/s under the actual common prior. -/
theorem allGood_mass_ge {N : ℕ} (hN : 0 < N)
    (L ν s : ℝ) (hL : 0 ≤ L) (hν : 0 ≤ ν) (hs : 0 < s) :
    1 - (Fintype.card I : ℝ) * L * ν * Real.sqrt (Fintype.card D) / s ≤
      (prior N hN).eventMass (allGood (I := I) (D := D) L ν s) := by
  have hbad := allGood_complement_mass_le (I := I) (D := D) hN L ν s hL hν hs
  rw [finite_complement_mass] at hbad
  linarith

/-- Conditional absolute-value domination by a pathwise envelope. This
retains the whole shared-path expectation in the payoff estimate. -/
theorem prefixConditionalMean_abs_le {N : ℕ} (t : PrefixType D N)
    (z b : NoisePath D N → ℝ) (hzb : ∀ ω, |z ω| ≤ b ω) :
    |prefixConditionalMean t z| ≤ prefixConditionalMean t b := by
  have hnum : |∑ ω, if ω ∈ prefixEvent t then pathPrior N ω * z ω else 0| ≤
      ∑ ω, if ω ∈ prefixEvent t then pathPrior N ω * b ω else 0 := by
    calc
      _ ≤ ∑ ω, |if ω ∈ prefixEvent t then pathPrior N ω * z ω else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro ω _
        by_cases hω : ω ∈ prefixEvent t
        · simp only [if_pos hω, abs_mul, abs_of_nonneg ((pathPrior N).nonneg ω)]
          exact mul_le_mul_of_nonneg_left (hzb ω) ((pathPrior N).nonneg ω)
        · simp [hω]
  unfold prefixConditionalMean
  rw [abs_div, abs_of_pos (prefixEvent_positive t)]
  exact div_le_div_of_nonneg_right hnum (prefixEvent_positive t).le

/-- Conditional payoff estimate with both inputs explicit: the pathwise
noise envelope and the regularization bound. Uniformity over `x` is preserved. -/
theorem good_type_feedback_bound {N : ℕ} {X A : Type} (L ν s η : ℝ)
    (t : PrefixType D N) (ht : t ∈ goodSet L ν s)
    (error : X → NoisePath D N → A → ℝ) (regularizer : X → A → ℝ)
    (hnoise : ∀ x ω a, |error x ω a| ≤ noiseBound L ν ω)
    (hreg : ∀ x a, |regularizer x a| ≤ 2 * η) :
    ∀ x a, |prefixConditionalMean t (fun ω => error x ω a) - regularizer x a| ≤ s + 2 * η := by
  intro x a
  calc
    _ ≤ |prefixConditionalMean t (fun ω => error x ω a)| + |regularizer x a| := abs_sub _ _
    _ ≤ prefixConditionalMean t (noiseBound L ν) + 2 * η :=
      add_le_add (prefixConditionalMean_abs_le t _ _ (fun ω => hnoise x ω a)) (hreg x a)
    _ ≤ _ := add_le_add_right ht _

/-- Simplex membership supplies the regularization estimate in lines 564–581.
The noise estimate remains an explicit input, rather than assuming PDE regularity. -/
theorem good_type_simplex_feedback_bound {N : ℕ} {X A : Type} [Fintype A]
    (L ν s η : ℝ) (hη : 0 ≤ η) (t : PrefixType D N) (ht : t ∈ goodSet L ν s)
    (error : X → NoisePath D N → A → ℝ) (σ : X → A → ℝ)
    (hnoise : ∀ x ω a, |error x ω a| ≤ noiseBound L ν ω)
    (hσ : ∀ x, IsProbability (σ x)) :
    ∀ x a, |prefixConditionalMean t (fun ω => error x ω a) - 2 * η * σ x a| ≤ s + 2 * η := by
  classical
  apply good_type_feedback_bound L ν s η t ht error (fun x a => 2 * η * σ x a) hnoise
  intro x a
  have hcoord : σ x a ≤ 1 := by
    rw [← (hσ x).2]
    exact Finset.single_le_sum (fun b _ => (hσ x).1 b) (Finset.mem_univ a)
  have hnonneg : 0 ≤ 2 * η * σ x a := mul_nonneg (by positivity) ((hσ x).1 a)
  rw [abs_of_nonneg hnonneg]
  nlinarith

/-- The original infinity-norm estimate, not merely a coordinate abbreviation. -/
theorem good_type_simplex_feedback_norm_bound {N : ℕ} {X A : Type} [Fintype A]
    (L ν s η : ℝ) (hs : 0 < s) (hη : 0 ≤ η)
    (t : PrefixType D N) (ht : t ∈ goodSet L ν s)
    (error : X → NoisePath D N → A → ℝ) (σ : X → A → ℝ)
    (hnoise : ∀ x ω a, |error x ω a| ≤ noiseBound L ν ω)
    (hσ : ∀ x, IsProbability (σ x)) :
    ∀ x, ‖fun a => prefixConditionalMean t (fun ω => error x ω a) - 2 * η * σ x a‖ ≤ s + 2 * η := by
  intro x
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ s + 2 * η)).mpr
  intro a
  simpa only [Real.norm_eq_abs] using
    good_type_simplex_feedback_bound L ν s η hη t ht error σ hnoise hσ x a

/-- The same explicit strategy-independent sets supply both required bounds.
Only the payoff envelope is conditional; their actual prior mass is established above. -/
theorem good_sets_probability_and_feedback {N : ℕ} (hN : 0 < N)
    {X : Type} {A : I → Type} [∀ i, Fintype (A i)]
    (L ν s η : ℝ) (hL : 0 ≤ L) (hν : 0 ≤ ν) (hs : 0 < s) (hη : 0 ≤ η)
    (error : ∀ i, X → NoisePath D N → A i → ℝ)
    (σ : ∀ i, X → PrefixType D N → A i → ℝ)
    (hnoise : ∀ i x ω a, |error i x ω a| ≤ noiseBound L ν ω)
    (hσ : ∀ i x t, IsProbability (σ i x t)) :
    (1 - (Fintype.card I : ℝ) * L * ν * Real.sqrt (Fintype.card D) / s ≤
      (prior N hN).eventMass (allGood (I := I) (D := D) L ν s)) ∧
    (∀ i t, t ∈ goodSet L ν s → ∀ x,
      ‖fun a => prefixConditionalMean t (fun ω => error i x ω a) - 2 * η * σ i x t a‖ ≤ s + 2 * η) := by
  refine ⟨allGood_mass_ge hN L ν s hL hν hs, ?_⟩
  intro i t ht x
  exact good_type_simplex_feedback_norm_bound L ν s η hs hη t ht (error i)
    (fun x => σ i x t) (hnoise i) (fun x => hσ i x t) x

end KM.GoodTypes
