import KM.ProductTV
import KM.FiniteDates

/-!
# The fixed finite noise/date prior and prefix observations

Source: `260908main5.tex`, lines 343–364 and 429–455.
This module constructs a finite prior independently of strategies. It does
not assert a Gaussian approximation or construct a PDE solution.
-/

noncomputable section

namespace KM.NoisePrior

open scoped BigOperators

local instance noisePriorPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def ofFinite {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : IsProbability w) : DiscreteProb Ω :=
  ⟨w, hw.1, (hasSum_fintype w).summable, by simpa only [tsum_fintype] using hw.2⟩

def uniformWeight (Ω : Type) [Fintype Ω] : Ω → ℝ := fun _ => 1 / Fintype.card Ω

theorem uniformWeight_positive (Ω : Type) [Fintype Ω] (hne : Nonempty Ω) (ω : Ω) :
    0 < uniformWeight Ω ω := by
  have hcard : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr hne
  unfold uniformWeight
  positivity

theorem uniformWeight_probability (Ω : Type) [Fintype Ω] (hne : Nonempty Ω) :
    IsProbability (uniformWeight Ω) := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Fintype.card_pos_iff.mpr hne).ne'
  constructor
  · intro ω
    exact (uniformWeight_positive Ω hne ω).le
  · simp [uniformWeight, hcard]

/-- The actual finite pushforward, including zero mass at unreachable profiles. -/
def pushMass {Ω T : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → T) (t : T) : ℝ := by
  classical
  exact ∑ ω, if f ω = t then w ω else 0

theorem pushMass_nonneg {Ω T : Type} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (f : Ω → T) (t : T) :
    0 ≤ pushMass w f t := by
  classical
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact hw ω
  · exact le_rfl

/-- Integration against the pushforward is integration after observation. -/
theorem pushMass_sum {Ω T : Type} [Fintype Ω] [Fintype T]
    (w : Ω → ℝ) (f : Ω → T) (g : T → ℝ) :
    (∑ t, pushMass w f t * g t) = ∑ ω, w ω * g (f ω) := by
  classical
  unfold pushMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [ite_mul, zero_mul]
  simp

theorem pushMass_probability {Ω T : Type} [Fintype Ω] [Fintype T]
    {w : Ω → ℝ} (hw : IsProbability w) (f : Ω → T) : IsProbability (pushMass w f) := by
  refine ⟨pushMass_nonneg hw.1 f, ?_⟩
  have h := pushMass_sum w f (fun _ => 1)
  simpa only [mul_one, hw.2] using h

def pushforward {Ω T : Type} [Fintype Ω] [Fintype T]
    (p : DiscreteProb Ω) (f : Ω → T) : DiscreteProb T :=
  ofFinite (pushMass p.mass f) (pushMass_probability ⟨p.nonneg, p.finite_total⟩ f)

theorem pushforward_eventMass {Ω T : Type} [Fintype Ω] [Fintype T]
    (p : DiscreteProb Ω) (f : Ω → T) (event : Set T) :
    (pushforward p f).eventMass event = p.eventMass (f ⁻¹' event) := by
  classical
  unfold DiscreteProb.eventMass
  simp only [tsum_fintype]
  have h := pushMass_sum p.mass f (fun t => if t ∈ event then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero] using h

theorem eventMass_pos_of_point {Ω : Type} [Fintype Ω]
    (p : DiscreteProb Ω) (event : Set Ω) {ω : Ω} (hω : ω ∈ event) (hp : 0 < p ω) :
    0 < p.eventMass event := by
  classical
  unfold DiscreteProb.eventMass
  rw [tsum_fintype]
  have hle : (if ω ∈ event then p ω else 0) ≤ ∑ x, if x ∈ event then p x else 0 :=
    Finset.single_le_sum (f := fun x => if x ∈ event then p x else 0)
      (fun x _ => by dsimp only; split_ifs; exact p.nonneg x; exact le_rfl) (Finset.mem_univ ω)
  rw [if_pos hω] at hle
  exact hp.trans_le hle

abbrev NoisePath (D : Type) (N : ℕ) := Fin N → D → Bool
abbrev PrefixType (D : Type) (N : ℕ) := Σ k : Fin N, Fin k.val → D → Bool

def observe {D : Type} {N : ℕ} (ω : NoisePath D N) (k : Fin N) : PrefixType D N :=
  ⟨k, fun j => ω ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩⟩

/-- Every prefix has a full-path continuation (unused increments are false). -/
theorem observe_reachable {D : Type} {N : ℕ} (t : PrefixType D N) :
    ∃ ω : NoisePath D N, observe ω t.1 = t := by
  classical
  rcases t with ⟨k, hist⟩
  let ω : NoisePath D N := fun j => if h : j.val < k.val then hist ⟨j.val, h⟩ else fun _ => false
  refine ⟨ω, ?_⟩
  change (⟨k, fun j : Fin k.val => ω ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩⟩ : PrefixType D N) = ⟨k, hist⟩
  apply congrArg (Sigma.mk k)
  funext j
  change (if h : j.val < k.val then hist ⟨j.val, h⟩ else fun _ => false) = hist j
  rw [dif_pos j.isLt]

theorem observe_date {D : Type} {N : ℕ} (ω : NoisePath D N) (k : Fin N) :
    (observe ω k).1 = k := rfl

/-- Prefix event at the observed date, the finite-tree analogue of F_k. -/
def prefixEvent {D : Type} {N : ℕ} (t : PrefixType D N) : Set (NoisePath D N) :=
  {ω | observe ω t.1 = t}

variable {I D : Type} [Fintype I] [Fintype D]

local instance noisePriorIDecidableEq : DecidableEq I := Classical.decEq I
local instance noisePriorDDecidableEq : DecidableEq D := Classical.decEq D

def pathPrior (N : ℕ) : DiscreteProb (NoisePath D N) :=
  ofFinite (uniformWeight (NoisePath D N))
    (uniformWeight_probability _ ⟨fun _ _ => false⟩)

/-- The uniform path mass factorizes into one factor 1/2 for each Boolean
coordinate at each increment. Thus the fixed path law is the fair-bit
product experiment encoded in the manuscript's Rademacher signs. -/
theorem pathPrior_fair_bit_factorization (N : ℕ) (ω : NoisePath D N) :
    pathPrior N ω = ∏ _k : Fin N, ∏ _d : D, (1 / 2 : ℝ) := by
  change (1 : ℝ) / Fintype.card (NoisePath D N) = _
  simp [NoisePath, Fintype.card_fun, ← one_div_pow]

def dateWeight (N : ℕ) : Fin N → ℝ := fun _ => 1 / N

def experimentWeight (N : ℕ) : NoisePath D N × (I → Fin N) → ℝ :=
  fun e => pathPrior N e.1 * ∏ i, dateWeight N (e.2 i)

theorem experimentWeight_probability {N : ℕ} (hN : 0 < N) :
    IsProbability (experimentWeight (I := I) (D := D) N) := by
  have hdate : IsProbability (fun k : I → Fin N => ∏ i, dateWeight N (k i)) :=
    jointLaw_isProbability fun _ => uniformDateWeight_isProbability hN
  constructor
  · intro e
    exact mul_nonneg ((pathPrior N).nonneg _) (hdate.1 _)
  · unfold experimentWeight
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hdate.2, mul_one, DiscreteProb.finite_total]

def experimentPrior (N : ℕ) (hN : 0 < N) :
    DiscreteProb (NoisePath D N × (I → Fin N)) :=
  ofFinite (experimentWeight N) (experimentWeight_probability hN)

def observeProfile {N : ℕ} (e : NoisePath D N × (I → Fin N)) : I → PrefixType D N :=
  fun i => observe e.1 (e.2 i)

/-- The strategy-independent common prior P_N is the actual pushforward of
one uniform noise path and independent uniform player dates. -/
def prior (N : ℕ) (hN : 0 < N) : DiscreteProb (I → PrefixType D N) :=
  pushforward (experimentPrior N hN) observeProfile

theorem prior_probability {N : ℕ} (hN : 0 < N) :
    IsProbability (prior (I := I) (D := D) N hN).mass :=
  ⟨(prior N hN).nonneg, (prior N hN).finite_total⟩

theorem experimentPrior_positive {N : ℕ} (hN : 0 < N)
    (e : NoisePath D N × (I → Fin N)) : 0 < experimentPrior N hN e := by
  change 0 < uniformWeight (NoisePath D N) e.1 * ∏ i, dateWeight N (e.2 i)
  apply mul_pos (uniformWeight_positive (NoisePath D N) ⟨fun _ _ => false⟩ e.1)
  apply Finset.prod_pos
  intro i _
  unfold dateWeight
  positivity

/-- Every type has a strictly positive marginal. All prefixes are retained;
no deletion of null types is needed for this full-support noise experiment. -/
theorem prior_positive_marginal {N : ℕ} (hN : 0 < N) (i : I) (t : PrefixType D N) :
    0 < typeMarginal I (prior N hN) i t := by
  unfold typeMarginal prior
  rw [pushforward_eventMass]
  obtain ⟨ω, hω⟩ := observe_reachable t
  let e : NoisePath D N × (I → Fin N) := (ω, fun _ => t.1)
  exact eventMass_pos_of_point (experimentPrior N hN) _ (ω := e) hω
    (experimentPrior_positive hN e)

/-- Distinct incompatible prefixes can have zero joint probability; the
pushforward gives zero to any profile with no common-path realization. -/
theorem prior_zero_of_unreachable {N : ℕ} (hN : 0 < N) (t : I → PrefixType D N)
    (hunreachable : ∀ e : NoisePath D N × (I → Fin N), observeProfile e ≠ t) :
    prior N hN t = 0 := by
  change pushMass (experimentPrior N hN).mass observeProfile t = 0
  simp only [pushMass, if_neg (hunreachable _), Finset.sum_const_zero]

/-- Integration under the actual prior reduces to the full finite path/date
experiment. This is a property of the defined pushforward, not an assumption. -/
theorem prior_expectation {N : ℕ} (hN : 0 < N) (g : (I → PrefixType D N) → ℝ) :
    (∑ t, prior N hN t * g t) =
      ∑ ω, pathPrior N ω * ∑ k : I → Fin N,
        (∏ i, dateWeight N (k i)) * g (observeProfile (ω, k)) := by
  change (∑ t, pushMass (experimentPrior N hN).mass observeProfile t * g t) = _
  rw [pushMass_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  change (∑ k, (pathPrior N ω * ∏ i, dateWeight N (k i)) * g (observeProfile (ω, k))) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Exact ex ante joint-action identity under P_N. The common noise is
averaged after the product of the player-specific date averages. -/
theorem prior_joint_action_identity {N : ℕ} (hN : 0 < N)
    (x : I → PrefixType D N → ℝ) :
    (∑ t, prior N hN t * ∏ i, x i (t i)) =
      ∑ ω : NoisePath D N, pathPrior N ω *
        ∏ i, ∑ k : Fin N, dateWeight N k * x i (observe ω k) := by
  rw [prior_expectation]
  have h := FiniteDates.shared_path_date_identity (fun ω : NoisePath D N => pathPrior N ω)
    (fun _ : I => dateWeight N) (fun i k ω => x i (observe ω k))
  simpa only [observeProfile, Finset.prod_mul_distrib] using h

/-- Product over opponents, encoded on I by giving the own coordinate value 1. -/
def opponentProduct (i : I) (z : I → ℝ) : ℝ := ∏ j, if j = i then 1 else z j

theorem product_replace_own (i : I) (z : I → ℝ) (c : ℝ) :
    (∏ j, if j = i then c else z j) = c * opponentProduct i z := by
  have h : (∏ j : I, if j = i then c else 1) = c := by simp
  calc
    (∏ j, if j = i then c else z j) =
        (∏ j : I, if j = i then c else 1) * opponentProduct i z := by
      unfold opponentProduct
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      split_ifs <;> simp
    _ = _ := by rw [h]

def dateAverage {N : ℕ} (x : I → PrefixType D N → ℝ) (i : I) (ω : NoisePath D N) : ℝ :=
  ∑ k, dateWeight N k * x i (observe ω k)

theorem own_date_observation_sum {N : ℕ} (ω : NoisePath D N) (t : PrefixType D N) :
    (∑ k : Fin N, if observe ω k = t then dateWeight N k else 0) =
      if ω ∈ prefixEvent t then (1 : ℝ) / N else 0 := by
  classical
  rw [Finset.sum_eq_single t.1]
  · by_cases h : observe ω t.1 = t <;> simp [dateWeight, prefixEvent, h]
  · intro k _ hkt
    have hneq : observe ω k ≠ t := by
      intro heq
      exact hkt (congrArg Sigma.fst heq)
    simp only [if_neg hneq]
  · simp

/-- Sum out all independent dates while conditioning on the own prefix.
The product of opponents' date averages remains on the fixed common path. -/
theorem conditional_date_sum {N : ℕ} (i : I) (t : PrefixType D N)
    (ω : NoisePath D N) (x : I → PrefixType D N → ℝ) :
    (∑ k : I → Fin N, if observe ω (k i) = t then
      (∏ j, dateWeight N (k j)) * opponentProduct i (fun j => x j (observe ω (k j))) else 0) =
      (if ω ∈ prefixEvent t then (1 : ℝ) / N else 0) *
        opponentProduct i (fun j => dateAverage x j ω) := by
  classical
  let f : I → Fin N → ℝ := fun j k => if j = i then
    (if observe ω k = t then dateWeight N k else 0) else dateWeight N k * x j (observe ω k)
  have hpoint (k : I → Fin N) :
      (if observe ω (k i) = t then (∏ j, dateWeight N (k j)) *
        opponentProduct i (fun j => x j (observe ω (k j))) else 0) = ∏ j, f j (k j) := by
    by_cases hown : observe ω (k i) = t
    · rw [if_pos hown]
      unfold opponentProduct
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp [f, hown]
      · simp [f, hji]
    · rw [if_neg hown]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [f, hown]
  simp_rw [hpoint]
  rw [FiniteDates.independent_date_sum f]
  have hfactor (j : I) : (∑ k, f j k) =
      if j = i then (if ω ∈ prefixEvent t then (1 : ℝ) / N else 0) else dateAverage x j ω := by
    by_cases hji : j = i
    · subst j
      simp only [f, ↓reduceIte]
      exact own_date_observation_sum ω t
    · simp only [f, if_neg hji, dateAverage]
  simp_rw [hfactor]
  exact product_replace_own i _ _

/-- The unnormalized opponent-action numerator under the actual prefix-type
prior. All products stay inside the common-path expectation. -/
theorem prior_conditional_numerator {N : ℕ} (hN : 0 < N) (i : I)
    (t : PrefixType D N) (x : I → PrefixType D N → ℝ) :
    (∑ u : I → PrefixType D N, if u i = t then
      prior N hN u * opponentProduct i (fun j => x j (u j)) else 0) =
      (1 / (N : ℝ)) * ∑ ω : NoisePath D N, if ω ∈ prefixEvent t then
        pathPrior N ω * opponentProduct i (fun j => dateAverage x j ω) else 0 := by
  classical
  have hexpect := prior_expectation hN (fun u =>
    if u i = t then opponentProduct i (fun j => x j (u j)) else 0)
  simp only [mul_ite, mul_zero] at hexpect
  rw [hexpect]
  change (∑ ω : NoisePath D N, pathPrior N ω *
    ∑ k : I → Fin N, if observe ω (k i) = t then
      (∏ j, dateWeight N (k j)) * opponentProduct i (fun j => x j (observe ω (k j))) else 0) = _
  simp_rw [conditional_date_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> ring

/-- The own date contributes exactly 1/N to the marginal; the remaining
factor is the probability of the observed prefix of the common noise. -/
theorem prior_marginal_eq_prefixMass {N : ℕ} (hN : 0 < N) (i : I) (t : PrefixType D N) :
    typeMarginal I (prior N hN) i t =
      (1 / (N : ℝ)) * (pathPrior N).eventMass (prefixEvent t) := by
  classical
  have havg (j : I) (ω : NoisePath D N) : dateAverage (fun _ _ => (1 : ℝ)) j ω = 1 := by
    simp only [dateAverage, mul_one, dateWeight]
    exact (uniformDateWeight_isProbability hN).2
  have h := prior_conditional_numerator hN i t (fun _ _ => 1)
  simpa only [typeMarginal, DiscreteProb.eventMass, tsum_fintype, opponentProduct,
    havg, ite_self, Set.mem_setOf_eq, Finset.prod_const_one, mul_one] using h

/-- A finite conditional expectation on a positive-mass prefix event. -/
def prefixConditionalMean {N : ℕ} (t : PrefixType D N) (z : NoisePath D N → ℝ) : ℝ := by
  classical
  exact (∑ ω, if ω ∈ prefixEvent t then pathPrior N ω * z ω else 0) /
    (pathPrior N).eventMass (prefixEvent t)

theorem prefixEvent_positive {N : ℕ} (t : PrefixType D N) :
    0 < (pathPrior N).eventMass (prefixEvent t) := by
  obtain ⟨ω, hω⟩ := observe_reachable t
  exact eventMass_pos_of_point (pathPrior N) _ hω
    (uniformWeight_positive _ ⟨fun _ _ => false⟩ ω)

/-- The conditional opponent-product identity for the actual defined prior:
conditioning on one's type gives E[∏_{j≠i} Z_j | observed prefix]. This holds
for any finite number of players and arbitrary real coordinate evaluations. -/
theorem conditional_opponent_product_identity {N : ℕ} (hN : 0 < N) (i : I)
    (t : PrefixType D N) (x : I → PrefixType D N → ℝ) :
    (∑ u : I → PrefixType D N, if u i = t then
      prior N hN u * opponentProduct i (fun j => x j (u j)) else 0) /
      typeMarginal I (prior N hN) i t =
        prefixConditionalMean t (fun ω => opponentProduct i (fun j => dateAverage x j ω)) := by
  classical
  rw [prior_conditional_numerator hN i t x, prior_marginal_eq_prefixMass hN i t]
  unfold prefixConditionalMean
  exact mul_div_mul_left _ _ (div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hN.ne'))

/-- Linearity of the finite prefix conditional expectation, the payoff-sum
step in lines 445–453. It does not move a product outside the expectation. -/
theorem prefixConditionalMean_sum {N : ℕ} {J : Type} [Fintype J]
    (t : PrefixType D N) (c : J → ℝ) (z : J → NoisePath D N → ℝ) :
    (∑ j, c j * prefixConditionalMean t (z j)) =
      prefixConditionalMean t (fun ω => ∑ j, c j * z j ω) := by
  classical
  unfold prefixConditionalMean
  simp only [← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : ω ∈ prefixEvent t
  · simp only [if_pos hω, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [if_neg hω, mul_zero, Finset.sum_const_zero]

end KM.NoisePrior
