import KM.ExceptionalSet

/-!
# Elementary algebra in Direct Belief Correction

These are the probability-preservation and comparison portions of
`lem:isotopy`, source lines 1206–1297.  The general construction of the moving
polytopal complex and its jointly continuous interpolation is not claimed here.
-/

noncomputable section

open scoped BigOperators

namespace KM.Geometry

/-- The full probability simplex, including its boundary. -/
def IsSimplexPoint {k : ℕ} (q : Fin k → ℝ) : Prop :=
  (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1

def interimPayoff {m k : ℕ} (G : PayoffMatrix m k) (q : Fin k → ℝ) (a : Fin m) : ℝ :=
  ∑ c, G a c * q c

def maximizers {m : ℕ} (u : Fin m → ℝ) : Set (Fin m) :=
  {a | ∀ b, u b ≤ u a}

def perturbTable {m k : ℕ} (G : PayoffMatrix m k) (e : Fin m → ℝ) : PayoffMatrix m k :=
  fun a c => G a c + e a

def correctionAtVertex {k : ℕ} (base moved : Fin k → ℝ) (lam : ℝ) : Fin k → ℝ :=
  fun c => ((1 + lam) * base c - moved c) / lam

def mixture {k : ℕ} (q r : Fin k → ℝ) (lam : ℝ) : Fin k → ℝ :=
  fun c => (q c + lam * r c) / (1 + lam)

theorem interimPayoff_perturb {m k : ℕ} (G : PayoffMatrix m k)
    (q : Fin k → ℝ) (hq : IsSimplexPoint q) (e : Fin m → ℝ) (a : Fin m) :
    interimPayoff (perturbTable G e) q a = interimPayoff G q a + e a := by
  simp only [interimPayoff, perturbTable, add_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, hq.2, mul_one]

/-- Exact algebraic return to the unperturbed barycenter. -/
theorem mixture_correctionAtVertex {k : ℕ} (base moved : Fin k → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    mixture moved (correctionAtVertex base moved lam) lam = base := by
  funext c
  dsimp [mixture, correctionAtVertex]
  have h0 : lam ≠ 0 := ne_of_gt hlam
  have h1 : 1 + lam ≠ 0 := by linarith
  field_simp
  ring

theorem correctionAtVertex_nonneg {k : ℕ} (base moved : Fin k → ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (hbound : ∀ c, moved c ≤ (1 + lam) * base c) :
    ∀ c, 0 ≤ correctionAtVertex base moved lam c := by
  intro c
  exact div_nonneg (sub_nonneg.mpr (hbound c)) (le_of_lt hlam)

theorem correctionAtVertex_sum {k : ℕ} (base moved : Fin k → ℝ)
    (hb : ∑ c, base c = 1) (hm : ∑ c, moved c = 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ c, correctionAtVertex base moved lam c = 1 := by
  simp only [correctionAtVertex, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hb, hm, mul_one]
  field_simp
  ring

/-- Step 4's formula really defines a probability distribution under its
explicit coordinate bound.  No geometric construction is hidden here. -/
theorem correctionAtVertex_simplex {k : ℕ} (base moved : Fin k → ℝ)
    (hb : IsSimplexPoint base) (hm : IsSimplexPoint moved)
    {lam : ℝ} (hlam : 0 < lam)
    (hbound : ∀ c, moved c ≤ (1 + lam) * base c) :
    IsSimplexPoint (correctionAtVertex base moved lam) := by
  exact ⟨correctionAtVertex_nonneg base moved hlam hbound,
    correctionAtVertex_sum base moved hb.2 hm.2 hlam⟩

theorem correctionAtVertex_zero {k : ℕ} (base : Fin k → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    correctionAtVertex base base lam = base := by
  funext c
  dsimp [correctionAtVertex]
  have h0 : lam ≠ 0 := ne_of_gt hlam
  field_simp
  ring

theorem correctionAtVertex_support {k : ℕ} (base moved : Fin k → ℝ)
    (lam : ℝ) (hsupport : ∀ c, moved c = 0 → base c = 0) :
    ∀ c, moved c = 0 → correctionAtVertex base moved lam c = 0 := by
  intro c hc
  simp [correctionAtVertex, hc, hsupport c hc]

def weightedBelief {n k : ℕ} (t : Fin n → ℝ) (v : Fin n → Fin k → ℝ) : Fin k → ℝ :=
  fun c => ∑ j, t j * v j c

/-- Convex interpolation in Step 5 preserves the probability simplex. -/
theorem weightedBelief_simplex {n k : ℕ} (t : Fin n → ℝ)
    (v : Fin n → Fin k → ℝ) (ht : IsSimplexPoint t)
    (hv : ∀ j, IsSimplexPoint (v j)) : IsSimplexPoint (weightedBelief t v) := by
  constructor
  · intro c
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ht.1 j) ((hv j).1 c)
  · dsimp [weightedBelief]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hv _).2, mul_one]
    exact ht.2

/-- Interpolating the prescribed corrections returns the corresponding
interpolation of the unperturbed vertices exactly. -/
theorem mixture_weighted_correction {n k : ℕ} (t : Fin n → ℝ)
    (base moved : Fin n → Fin k → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    mixture (weightedBelief t moved)
      (weightedBelief t (fun j => correctionAtVertex (base j) (moved j) lam)) lam =
        weightedBelief t base := by
  funext c
  have hl : lam ≠ 0 := ne_of_gt hlam
  have h1 : 1 + lam ≠ 0 := by linarith
  dsimp [mixture, weightedBelief, correctionAtVertex]
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [mul_div_cancel₀ _ hl]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← add_sub_assoc, add_sub_cancel_left]
  simp_rw [← mul_assoc, mul_comm (t _) (1 + lam), mul_assoc, ← Finset.mul_sum]
  exact mul_div_cancel_left₀ _ h1

theorem correctionAtVertex_bound_from_relative {k : ℕ} (base moved : Fin k → ℝ)
    (hb : IsSimplexPoint base) {θ κ lam : ℝ}
    (hrelative : ∀ c, moved c ≤ (1 + θ * κ) * base c)
    (hmass : θ * κ ≤ lam) : ∀ c, moved c ≤ (1 + lam) * base c := by
  intro c
  exact (hrelative c).trans (mul_le_mul_of_nonneg_right (by linarith) (hb.1 c))

/-- The final sign argument preserves the entire maximizer set, including
ties.  The geometric sign correspondence remains an explicit premise. -/
theorem maximizers_eq_of_comparisons {m : ℕ} (u v : Fin m → ℝ)
    (h : ∀ a b, 0 ≤ u a - u b ↔ 0 ≤ v a - v b) :
    maximizers u = maximizers v := by
  ext a
  simp only [maximizers, Set.mem_setOf_eq]
  constructor
  · intro hu b
    exact sub_nonneg.mp ((h a b).mp (sub_nonneg.mpr (hu b)))
  · intro hv b
    exact sub_nonneg.mp ((h a b).mpr (sub_nonneg.mpr (hv b)))

abbrev simplex (k : ℕ) := {q : Fin k → ℝ // IsSimplexPoint q}

/-- Coordinatewise form of the finite-dimensional infinity-norm error ball. -/
abbrev errorBall (m : ℕ) (κ : ℝ) := {e : Fin m → ℝ // ∀ a, |e a| ≤ κ}

/-- Exact construction target of `lem:isotopy`, including joint continuity,
ties, normalization at zero error, support, and arbitrary larger mass.
The generic existence theorem is proved in `KM.DirectBeliefCorrectionProof`. -/
def DirectBeliefCorrectionAt {m k : ℕ} (G : PayoffMatrix m k) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ κ : ℝ, 0 < κ → κ < r → C * κ ≤ 1 / 2 →
      ∀ lam : ℝ, 2 * C * κ ≤ lam →
        ∃ R : simplex k × errorBall m κ → simplex k,
          Continuous R ∧
          (∀ q e, maximizers (interimPayoff G
            (mixture q.val (R (q, e)).val lam)) =
              maximizers (fun a => interimPayoff G q.val a + e.val a)) ∧
          (∀ q e, e.val = 0 → R (q, e) = q) ∧
          (∀ q e c, q.val c = 0 → (R (q, e)).val c = 0)

/-- The full statement, proved by `directBeliefCorrectionStatement_proved` in
`KM.DirectBeliefCorrectionProof`. -/
def DirectBeliefCorrectionStatement : Prop :=
  ∀ m k : ℕ, 0 < m → 0 < k → ∀ G : PayoffMatrix m k,
    G ∉ exceptionalSet m k → DirectBeliefCorrectionAt G

end KM.Geometry
