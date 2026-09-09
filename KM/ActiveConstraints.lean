import KM.SignCells

/-! The perturbation-direction argument for vertices, `lem:isotopy` 1249. -/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace KM.Geometry

theorem weakSignConstraint_iff_of_sign_eq (s : SignType) {x y : ℝ}
    (h : SignType.sign x = SignType.sign y) :
    weakSignConstraint s x ↔ weakSignConstraint s y := by
  cases s with
  | neg =>
    change x ≤ 0 ↔ y ≤ 0
    rw [← sign_nonpos_iff, h, sign_nonpos_iff]
  | zero =>
    change x = 0 ↔ y = 0
    rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
  | pos =>
    change 0 ≤ x ↔ 0 ≤ y
    rw [← sign_nonneg_iff, h, sign_nonneg_iff]

/-- Any direction annihilating the normalization and every active comparison
can be followed a small distance in both directions inside the weak cell. -/
theorem active_direction_feasible_near_zero {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) {q : Fin k → ℝ} (hq : q ∈ weakSignCell H s)
    (u : Fin k → ℝ) (hsum : ∑ c, u c = 0)
    (hactive : ∀ r, dotProduct (evaluatedRow H r) q = 0 →
      dotProduct (evaluatedRow H r) u = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, q + t • u ∈ weakSignCell H s := by
  let f : RowLabel m k → ℝ → ℝ :=
    fun r t => dotProduct (evaluatedRow H r) (q + t • u)
  have hf : ∀ r, ContinuousAt (f r) 0 := by
    intro r
    exact (by fun_prop : Continuous (f r)).continuousAt
  have hz : ∀ r, f r 0 = 0 → ∀ t, f r t = 0 := by
    intro r hr t
    have hq0 : dotProduct (evaluatedRow H r) q = 0 := by simpa [f] using hr
    simp only [f, dotProduct_add, dotProduct_smul, hq0, hactive r hq0, smul_zero, add_zero]
  filter_upwards [finite_signs_eventually_of_zero_persistence f 0 hf hz] with t ht
  constructor
  · constructor
    · intro c
      have hc := ht (Sum.inl c)
      simp [f, evaluatedRow, dotProduct] at hc
      exact sign_nonneg_iff.mp (hc ▸ (sign_nonneg_iff.mpr (hq.1.1 c)))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hq.1.2, hsum, mul_zero, add_zero]
  · intro r
    have hr : SignType.sign (dotProduct (evaluatedRow H r) (q + t • u)) =
        SignType.sign (dotProduct (evaluatedRow H r) q) := by simpa [f] using ht r
    exact (weakSignConstraint_iff_of_sign_eq (s r) hr).mpr (hq.2 r)

/-- An extreme point admits no nonzero direction annihilating its active
constraints and normalization.  This proves the rank argument's geometric
part without assuming a basis or a candidate representation. -/
theorem extreme_active_direction_eq_zero {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) {q : Fin k → ℝ}
    (hq : q ∈ (weakSignCell H s).extremePoints ℝ)
    (u : Fin k → ℝ) (hsum : ∑ c, u c = 0)
    (hactive : ∀ r, dotProduct (evaluatedRow H r) q = 0 →
      dotProduct (evaluatedRow H r) u = 0) : u = 0 := by
  obtain ⟨radius, hr, hnear⟩ := Metric.eventually_nhds_iff.mp
    (active_direction_feasible_near_zero H s hq.1 u hsum hactive)
  have hplus : q + (radius / 2) • u ∈ weakSignCell H s := by
    apply hnear
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hminus : q + (-radius / 2) • u ∈ weakSignCell H s := by
    apply hnear
    rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith
  have hsegment : q ∈ openSegment ℝ (q + (radius / 2) • u) (q + (-radius / 2) • u) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hqeq := hq.2 hplus hminus hsegment
  funext c
  have hc := congrFun hqeq c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
  have hmul : (radius / 2) * u c = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (by positivity))

#print axioms extreme_active_direction_eq_zero

end KM.Geometry
