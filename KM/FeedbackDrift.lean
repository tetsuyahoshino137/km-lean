import KM.PayoffExtension
import KM.RegularizedResponse

/-! The actual many-player bounded Lipschitz drift used in the PDE.
Coordinates are all player/action pairs; this does not assert a PDE solution. -/
noncomputable section
namespace KM.Analysis
open KM.Regularization
open scoped BigOperators NNReal BoundedContinuousFunction
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  [∀ i, Nonempty (A i)]

def feedbackDrift (η : ℝ) (Y : PayoffSpace I A) : PayoffSpace I A :=
  WithLp.toLp 2 (fun c => response η (fun a => Y ⟨c.1,a⟩) c.2)

theorem feedbackDrift_simplexes (η : ℝ) (Y : PayoffSpace I A) :
    BlockSimplexes (feedbackDrift η Y) := by
  intro i
  exact response_simplex η (fun a : A i => Y ⟨i,a⟩)

theorem simplex_sum_sq_le_one {B : Type*} [Fintype B] {x : B → ℝ} (hx : Simplex x) :
    ∑ b, (x b)^2 ≤ 1 := by
  classical
  calc
    ∑ b, (x b)^2 ≤ ∑ b, x b := by
      apply Finset.sum_le_sum
      intro b _
      have hb : x b ≤ 1 := by
        simpa only [hx.2] using Finset.single_le_sum (f := x)
          (fun a _ => hx.1 a) (Finset.mem_univ b)
      nlinarith [hx.1 b]
    _ = 1 := hx.2

theorem feedbackDrift_bound (η : ℝ) (Y : PayoffSpace I A) :
    ‖feedbackDrift η Y‖ ≤ Real.sqrt (Fintype.card I) := by
  have hs : ‖feedbackDrift η Y‖^2 ≤ (Fintype.card I : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs,Fintype.sum_sigma]
    calc
      _ ≤ ∑ i : I, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        simplex_sum_sq_le_one (feedbackDrift_simplexes η Y i)
      _ = _ := by simp
  have hr := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card I))
  have hp := Real.sqrt_nonneg (Fintype.card I : ℝ)
  nlinarith [norm_nonneg (feedbackDrift η Y)]

theorem feedbackDrift_strong_bound {η : ℝ} (hη : 0 < η) (Y W : PayoffSpace I A) :
    2*η*‖feedbackDrift η Y-feedbackDrift η W‖^2 ≤
      ∑ c : PayoffCoordinate I A,
        (feedbackDrift η Y c-feedbackDrift η W c)*(Y c-W c) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs,Fintype.sum_sigma]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact response_strong_bound hη (fun a => Y ⟨i,a⟩) (fun a => W ⟨i,a⟩)

theorem feedbackDrift_lipschitz {η : ℝ} (hη : 0 < η) :
    LipschitzWith ⟨1/(2*η),by positivity⟩ (feedbackDrift (I := I) (A := A) η) := by
  apply LipschitzWith.of_dist_le_mul
  intro Y W
  let Q := ‖feedbackDrift η Y-feedbackDrift η W‖
  let S := ‖Y-W‖
  have hQ : 0 ≤ Q := norm_nonneg _
  have hS : 0 ≤ S := norm_nonneg _
  have hstrong := feedbackDrift_strong_bound hη Y W
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun c => feedbackDrift η Y c-feedbackDrift η W c) (fun c => Y c-W c)
  have heqQ : (∑ c : PayoffCoordinate I A, (feedbackDrift η Y c-feedbackDrift η W c)^2) = Q^2 := by
    simp [Q,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  have heqS : (∑ c : PayoffCoordinate I A, (Y c-W c)^2) = S^2 := by
    simp [S,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  rw [heqQ,heqS] at hcs
  change 2*η*Q^2 ≤ _ at hstrong
  have hR : 0 ≤ ∑ c : PayoffCoordinate I A,
      (feedbackDrift η Y c-feedbackDrift η W c)*(Y c-W c) :=
    (by positivity : 0 ≤ 2*η*Q^2).trans hstrong
  have hbound : Q*(2*η) ≤ S := by
    by_cases hz : Q = 0
    · simp [hz,hS]
    · have hpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hz)
      have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 2*η*Q^2) hstrong 2
      have hsquare' : (Q*(2*η))^2 * Q^2 ≤ S^2 * Q^2 := by nlinarith only [hsquare,hcs]
      have hcancel := (mul_le_mul_right (sq_pos_of_pos hpos)).mp hsquare'
      exact (sq_le_sq₀ (by positivity) hS).mp hcancel
  change Q ≤ (1/(2*η))*S
  rw [one_div,mul_comm ((2*η)⁻¹),← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity : 0 < 2*η)).mpr hbound

def feedbackDriftBCF (η : ℝ) (hη : 0 < η) : PayoffSpace I A →ᵇ PayoffSpace I A :=
  BoundedContinuousFunction.ofNormedAddCommGroup (feedbackDrift η)
    (feedbackDrift_lipschitz hη).continuous (Real.sqrt (Fintype.card I)) (feedbackDrift_bound η)

#print axioms feedbackDrift_bound
#print axioms feedbackDrift_lipschitz
end KM.Analysis
