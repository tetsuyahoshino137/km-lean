import KM.AffineCandidates

/-! Simultaneous sign stability in `lem:isotopy` Step 2, 1243–1245. -/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace KM.Geometry

theorem rowDelta_affine_combination {m k : ℕ} (r : RowLabel m k)
    (e f : Fin m → ℝ) (t : ℝ) :
    rowDelta ((1 - t) • e + t • f) r =
      (1 - t) * rowDelta e r + t * rowDelta f r := by
  rcases r with j | (p | u)
  · simp [rowDelta]
  · simp only [rowDelta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [rowDelta]

/-- The fixed inverse formula is affine in the entire error vector; this
identity holds for arbitrary real interpolation parameters. -/
theorem affineCandidate_affine_combination {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (e f : Fin m → ℝ) (t : ℝ) :
    affineCandidate G B ((1 - t) • e + t • f) =
      (1 - t) • affineCandidate G B e + t • affineCandidate G B f := by
  have hrhs : (Fin.cons 1 (fun i => -rowDelta ((1 - t) • e + t • f) (B i)) :
      Fin (n + 1) → ℝ) =
      (1 - t) • (Fin.cons 1 (fun i => -rowDelta e (B i)) : Fin (n + 1) → ℝ) +
        t • (Fin.cons 1 (fun i => -rowDelta f (B i)) : Fin (n + 1) → ℝ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        rowDelta_affine_combination]
      ring
  dsimp [affineCandidate]
  rw [hrhs, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- A finite family of continuous nonzero evaluations keeps every sign in
one neighborhood.  This includes both positive and negative signs. -/
theorem finite_nonzero_signs_eventually {E ι : Type*} [TopologicalSpace E] [Finite ι]
    (f : ι → E → ℝ) (x₀ : E) (hf : ∀ i, ContinuousAt (f i) x₀)
    (hnz : ∀ i, f i x₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, ∀ i, SignType.sign (f i x) = SignType.sign (f i x₀) := by
  apply Filter.eventually_all.mpr
  intro i
  rcases (hnz i).lt_or_gt with hneg | hpos
  · filter_upwards [(hf i).eventually (eventually_lt_nhds hneg)] with x hx
    rw [sign_neg hx, sign_neg hneg]
  · filter_upwards [(hf i).eventually (eventually_gt_nhds hpos)] with x hx
    rw [sign_pos hx, sign_pos hpos]

theorem finite_nonzero_signs_radius {E ι : Type*} [PseudoMetricSpace E] [Finite ι]
    (f : ι → E → ℝ) (x₀ : E) (hf : ∀ i, ContinuousAt (f i) x₀)
    (hnz : ∀ i, f i x₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, dist x x₀ < r →
      ∀ i, SignType.sign (f i x) = SignType.sign (f i x₀) := by
  exact Metric.eventually_nhds_iff.mp (finite_nonzero_signs_eventually f x₀ hf hnz)

/-- Explicit conditional intermediate result: zero evaluations must first be
proved identically zero; continuity alone would not preserve their signs. -/
theorem finite_signs_eventually_of_zero_persistence {E ι : Type*}
    [TopologicalSpace E] [Finite ι] (f : ι → E → ℝ) (x₀ : E)
    (hf : ∀ i, ContinuousAt (f i) x₀)
    (hz : ∀ i, f i x₀ = 0 → ∀ x, f i x = 0) :
    ∀ᶠ x in 𝓝 x₀, ∀ i, SignType.sign (f i x) = SignType.sign (f i x₀) := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases h : f i x₀ = 0
  · exact Filter.Eventually.of_forall fun x => by rw [hz i h x, h]
  · exact (finite_nonzero_signs_eventually (fun _ : Unit => f i) x₀
      (fun _ => hf i) (fun _ => h)).mono fun x hx => hx ()

theorem row_evaluation_continuous {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (B : Fin n → RowLabel m (n + 1)) (r : RowLabel m (n + 1)) :
    Continuous (fun e : Fin m → ℝ =>
      ∑ c, evaluatedRow (perturbTable G e) r c * affineCandidate G B e c) := by
  simp_rw [evaluatedRow_perturb]
  apply continuous_finset_sum
  intro c hc
  apply Continuous.mul
  · exact continuous_const.add (rowDelta_continuous r)
  · exact (continuous_apply c).comp (affineCandidate_continuous G B)

/-- The generic determinant implication also holds for lists with repeated
labels: their determinant is zero at every payoff table. -/
theorem rowList_vanishing_persists {m k : ℕ} {G : PayoffMatrix m k}
    (hG : G ∉ exceptionalSet m k) (f : Fin k → RowLabel m k)
    (hvanish : Matrix.det (fun i j => evaluatedRow G (f i) j) = 0)
    (H : PayoffMatrix m k) : Matrix.det (fun i j => evaluatedRow H (f i) j) = 0 := by
  by_cases hf : Function.Injective f
  · let s : RowSelection m k := ⟨f, hf⟩
    have h0 : polynomialValue G (determinantPolynomial s) = 0 := by
      rw [polynomialValue_determinant]
      exact hvanish
    have h1 := vanished_generic_determinant_vanishes_everywhere hG s h0 H
    rw [polynomialValue_determinant] at h1
    exact h1
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
    exact Matrix.det_zero_of_row_eq hne (by rw [hij])

end KM.Geometry
