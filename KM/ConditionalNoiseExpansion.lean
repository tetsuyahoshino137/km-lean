import KM.FiniteExpectation
import KM.NoiseMoments
import KM.LaplacianTrace

/-!
# Actual conditional vector moments of finite fair-bit innovations

The conditional law is the original finite path law restricted to the entire
observed prefix. All linear and quadratic identities below are finite-sum
identities, with arbitrary coefficients fixed at that prefix. No Markov
assumption, Taylor estimate, or PDE solution is an input.

Source: `260908main5.tex`, lines 345–353 and 1670–1700.
-/

noncomputable section
namespace KM.NoiseMoments
open NoisePrior
open scoped BigOperators

variable {D : Type} [Fintype D]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance conditionalNoiseDDecidableEq : DecidableEq D := Classical.decEq D

/-- The actual path probability conditional on the full observed prefix. -/
def prefixLaw {N : ℕ} (t : PrefixType D N) : DiscreteProb (NoisePath D N) :=
  (pathPrior N).condition (prefixEvent t) (prefixEvent_positive t)

theorem prefixLaw_mean_real {N : ℕ} (t : PrefixType D N) (f : NoisePath D N → ℝ) :
    (prefixLaw t).mean f = prefixConditionalMean t f := by
  exact DiscreteProb.condition_mean_real _ _ _ f

/-- Any coefficient depending on the entire observed history is constant on
the conditioning event. It may depend on every past bit, not only a state. -/
theorem prefixLaw_freeze_history {N : ℕ} (t : PrefixType D N)
    (f : PrefixType D N → NoisePath D N → F) :
    (prefixLaw t).mean (fun ω => f (observe ω t.1) ω) = (prefixLaw t).mean (f t) := by
  apply DiscreteProb.condition_mean_congr
  intro ω hω
  change observe ω t.1 = t at hω
  dsimp only
  rw [hω]

/-- The actual scaled next innovation, as a Euclidean vector. -/
def noiseVector {N : ℕ} (ν h : ℝ) (ω : NoisePath D N) (k : Fin N) :
    EuclideanSpace ℝ D := WithLp.toLp 2 (scaledIncrement ν h ω k)

theorem noiseVector_one_eq {N : ℕ} (ω : NoisePath D N) (k : Fin N) :
    noiseVector 1 1 ω k = WithLp.toLp 2 (increment ω k) := by
  ext j
  simp [noiseVector, scaledIncrement]

theorem noiseVector_eq_smul {N : ℕ} (ν h : ℝ) (ω : NoisePath D N) (k : Fin N) :
    noiseVector ν h ω k = (ν * Real.sqrt h) • noiseVector 1 1 ω k := by
  rw [noiseVector_one_eq]
  rfl

theorem noiseVector_one_norm {N : ℕ} (ω : NoisePath D N) (k : Fin N) :
    ‖noiseVector 1 1 ω k‖ = Real.sqrt (Fintype.card D) := by
  rw [noiseVector_one_eq]
  exact increment_norm ω k

theorem noiseVector_mean {N : ℕ} (t : PrefixType D N) (ν h : ℝ) :
    (prefixLaw t).mean (fun ω => noiseVector ν h ω t.1) = 0 := by
  ext j
  have hc := DiscreteProb.mean_clm (prefixLaw t) (EuclideanSpace.proj j)
    (fun ω => noiseVector ν h ω t.1)
  change (prefixLaw t).mean (fun ω => scaledIncrement ν h ω t.1 j) =
    ((prefixLaw t).mean (fun ω => noiseVector ν h ω t.1)) j at hc
  rw [prefixLaw_mean_real, scaled_next_increment_mean] at hc
  exact hc.symm

theorem euclidean_sum_single (x : EuclideanSpace ℝ D) :
    (∑ j, x j • EuclideanSpace.single j 1) = x := by
  ext k
  change (EuclideanSpace.proj k) (∑ j, x j • EuclideanSpace.single j 1) = x k
  rw [map_sum]
  simp [map_smul, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single_apply]

/-- Coordinate expansion of an arbitrary continuous bilinear map; no symmetry
of the bilinear map is assumed. -/
theorem bilinear_coordinate_expansion
    (M : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F)
    (x y : EuclideanSpace ℝ D) :
    M x y = ∑ j, ∑ k, (x j * y k) •
      M (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
  calc
    M x y = M (∑ j, x j • EuclideanSpace.single j 1)
        (∑ k, y k • EuclideanSpace.single k 1) := by
      rw [euclidean_sum_single, euclidean_sum_single]
    _ = _ := by
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]

/-- The actual conditional covariance contracts an arbitrary bilinear map
against the Euclidean diagonal, including zero-dimensional spaces. -/
theorem noiseVector_bilinear_mean {N : ℕ} (t : PrefixType D N)
    (ν h : ℝ) (hh : 0 ≤ h)
    (M : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F) :
    (prefixLaw t).mean (fun ω => M (noiseVector ν h ω t.1) (noiseVector ν h ω t.1)) =
      (ν ^ 2 * h) • ∑ j, M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  have he : (fun ω => M (noiseVector ν h ω t.1) (noiseVector ν h ω t.1)) =
      (fun ω => ∑ j, ∑ k, (noiseVector ν h ω t.1 j * noiseVector ν h ω t.1 k) •
        M (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) :=
    funext (fun ω => bilinear_coordinate_expansion M _ _)
  rw [he]
  simp_rw [DiscreteProb.mean_sum, DiscreteProb.mean_smul_const]
  change (∑ j, ∑ k, (prefixLaw t).mean (fun ω =>
    scaledIncrement ν h ω t.1 j * scaledIncrement ν h ω t.1 k) •
      M (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) = _
  simp_rw [prefixLaw_mean_real, scaled_next_increment_covariance t ν h hh]
  simp [Finset.smul_sum]

/-- A single controlled Euler displacement. Its drift is fixed only after the
full prefix is fixed, so history-dependent controls are allowed. -/
def displacement {N : ℕ} (h ν : ℝ) (b : EuclideanSpace ℝ D)
    (t : PrefixType D N) (ω : NoisePath D N) : EuclideanSpace ℝ D :=
  h • b + noiseVector ν h ω t.1

theorem displacement_mean {N : ℕ} (t : PrefixType D N) (ν h : ℝ)
    (b : EuclideanSpace ℝ D) :
    (prefixLaw t).mean (displacement h ν b t) = h • b := by
  change (prefixLaw t).mean (fun ω => h • b + noiseVector ν h ω t.1) = _
  simp only [DiscreteProb.mean_add, DiscreteProb.mean_const,
    noiseVector_mean, add_zero]

theorem displacement_linear_mean {N : ℕ} (t : PrefixType D N) (ν h : ℝ)
    (b : EuclideanSpace ℝ D) (A : EuclideanSpace ℝ D →L[ℝ] F) :
    (prefixLaw t).mean (fun ω => A (displacement h ν b t ω)) = h • A b := by
  rw [DiscreteProb.mean_clm, displacement_mean, map_smul]

/-- Enumeration-independent first-order identity. -/
theorem displacement_linear_tsum {N : ℕ} (t : PrefixType D N) (ν h : ℝ)
    (b : EuclideanSpace ℝ D) (A : EuclideanSpace ℝ D →L[ℝ] F) :
    (∑' ω, prefixLaw t ω • A (displacement h ν b t ω)) = h • A b := by
  rw [← DiscreteProb.mean_eq_tsum]
  exact displacement_linear_mean t ν h b A

theorem displacement_bilinear_mean {N : ℕ} (t : PrefixType D N)
    (ν h : ℝ) (hh : 0 ≤ h) (b : EuclideanSpace ℝ D)
    (M : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F) :
    (prefixLaw t).mean (fun ω => M (displacement h ν b t ω) (displacement h ν b t ω)) =
      h ^ 2 • M b b + (ν ^ 2 * h) •
        ∑ j, M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  have hc₁ : (prefixLaw t).mean (fun ω => M (h • b) (noiseVector ν h ω t.1)) = 0 := by
    rw [DiscreteProb.mean_clm, noiseVector_mean, map_zero]
  have hc₂ : (prefixLaw t).mean (fun ω => M (noiseVector ν h ω t.1) (h • b)) = 0 := by
    change (prefixLaw t).mean (fun ω => M.flip (h • b) (noiseVector ν h ω t.1)) = 0
    rw [DiscreteProb.mean_clm, noiseVector_mean, map_zero]
  simp only [displacement, map_add, ContinuousLinearMap.add_apply]
  rw [DiscreteProb.mean_add, DiscreteProb.mean_add, DiscreteProb.mean_add,
    DiscreteProb.mean_const, hc₁, hc₂, noiseVector_bilinear_mean t ν h hh]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, pow_two, add_zero, zero_add]

/-- Enumeration-independent form, useful when specializing the coordinate
type and reindexing the finite noise tree. -/
theorem displacement_bilinear_tsum {N : ℕ} (t : PrefixType D N)
    (ν h : ℝ) (hh : 0 ≤ h) (b : EuclideanSpace ℝ D)
    (M : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F) :
    (∑' ω, prefixLaw t ω • M (displacement h ν b t ω) (displacement h ν b t ω)) =
      h ^ 2 • M b b + (ν ^ 2 * h) •
        ∑ j, M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  rw [← DiscreteProb.mean_eq_tsum]
  exact displacement_bilinear_mean t ν h hh b M

/-- Explicit full-history form of the first-order conditional identity. -/
theorem adapted_displacement_linear_mean {N : ℕ} (t : PrefixType D N) (ν h : ℝ)
    (b : PrefixType D N → EuclideanSpace ℝ D)
    (A : PrefixType D N → EuclideanSpace ℝ D →L[ℝ] F) :
    (prefixLaw t).mean (fun ω => A (observe ω t.1)
      (h • b (observe ω t.1) + noiseVector ν h ω t.1)) = h • A t (b t) := by
  change (prefixLaw t).mean (fun ω =>
    (fun s ω => A s (displacement h ν (b s) t ω)) (observe ω t.1) ω) = _
  exact (prefixLaw_freeze_history t
    (fun s ω => A s (displacement h ν (b s) t ω))).trans
      (displacement_linear_mean t ν h (b t) (A t))

/-- Explicit full-history form of the second-order conditional identity.
Both drift and bilinear coefficients can depend arbitrarily on the prefix. -/
theorem adapted_displacement_bilinear_mean {N : ℕ} (t : PrefixType D N)
    (ν h : ℝ) (hh : 0 ≤ h) (b : PrefixType D N → EuclideanSpace ℝ D)
    (M : PrefixType D N → EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D →L[ℝ] F) :
    (prefixLaw t).mean (fun ω => M (observe ω t.1)
      (h • b (observe ω t.1) + noiseVector ν h ω t.1)
      (h • b (observe ω t.1) + noiseVector ν h ω t.1)) =
      h ^ 2 • M t (b t) (b t) + (ν ^ 2 * h) •
        ∑ j, M t (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  change (prefixLaw t).mean (fun ω =>
    (fun s ω => M s (displacement h ν (b s) t ω) (displacement h ν (b s) t ω))
      (observe ω t.1) ω) = _
  exact (prefixLaw_freeze_history t
    (fun s ω => M s (displacement h ν (b s) t ω) (displacement h ν (b s) t ω))).trans
      (displacement_bilinear_mean t ν h hh (b t) (M t))

section FiniteCoordinates
variable {d : ℕ}

/-- First-order identity with the standard finite-coordinate enumeration. -/
theorem displacement_linear_mean_fin {N : ℕ} (t : PrefixType (Fin d) N) (ν h : ℝ)
    (b : Analysis.Space d) (A : Analysis.Space d →L[ℝ] F) :
    (prefixLaw t).mean (fun ω => A (displacement h ν b t ω)) = h • A b := by
  rw [DiscreteProb.mean_eq_tsum]
  exact displacement_linear_tsum t ν h b A

/-- Finite-coordinate version using the same trace as the actual Laplacian. -/
theorem displacement_bilinear_mean_trace {N : ℕ} (t : PrefixType (Fin d) N)
    (ν h : ℝ) (hh : 0 ≤ h) (b : Analysis.Space d)
    (M : Analysis.Space d →L[ℝ] Analysis.Space d →L[ℝ] F) :
    (prefixLaw t).mean (fun ω => M (displacement h ν b t ω) (displacement h ν b t ω)) =
      h ^ 2 • M b b + (ν ^ 2 * h) • Analysis.traceBilinear d M := by
  rw [DiscreteProb.mean_eq_tsum]
  have he := displacement_bilinear_tsum t ν h hh b M
  unfold Analysis.traceBilinear
  convert he using 1 <;> congr!

end FiniteCoordinates

end KM.NoiseMoments
