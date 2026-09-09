import KM.NashMap
import FixedPointTheorems.brouwer

/-! Existence for every finite system of continuous evaluation vectors.
The vector may depend on the candidate's own coordinates. At a solution,
each vector is held fixed while pure actions are compared. -/
noncomputable section
namespace KM.FeedbackExistence
open scoped BigOperators
open KM.Regularization KM.NashMap
variable {C : Type*} [Fintype C] {A : C → Type*}
  [∀ c, Fintype (A c)] [∀ c, Nonempty (A c)]

def strategySet (A : C → Type*) [∀ c, Fintype (A c)] :
    Set (∀ c, A c → ℝ) := {x | ∀ c, Simplex (x c)}

theorem strategySet_compact : IsCompact (strategySet A) :=
  isCompact_pi_infinite (fun c => isCompact_stdSimplex (A c))

theorem strategySet_convex : Convex ℝ (strategySet A) := by
  intro x hx y hy a b ha hb hab c
  exact convex_stdSimplex ℝ (A c) (hx c) (hy c) ha hb hab

theorem strategySet_nonempty : (strategySet A).Nonempty := by
  classical
  refine ⟨fun c a => if a = Classical.choice (inferInstance : Nonempty (A c))
    then 1 else 0, ?_⟩
  intro c
  constructor
  · intro a; dsimp only; split_ifs <;> norm_num
  · simp

theorem continuous_evaluation_equilibrium
    (w : strategySet A → ∀ c, A c → ℝ) (hw : Continuous w) :
    ∃ x : strategySet A, ∀ c, supportMax (x.val c) (w x c) := by
  let f : strategySet A → strategySet A := fun x =>
    ⟨fun c => improve (x.val c) (w x c), fun c => improve_simplex (x.property c)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro c
    exact improve_continuous (fun x : strategySet A => x.val c)
      (fun x => w x c) ((continuous_apply c).comp continuous_subtype_val)
      ((continuous_apply c).comp hw)
  obtain ⟨x, hx⟩ := brouwer_fixed_point (strategySet A) strategySet_convex
    strategySet_compact strategySet_nonempty ⟨f, hf⟩
  refine ⟨x, fun c => fixed_improve_support (x.property c) ?_⟩
  exact congrFun (congrArg Subtype.val hx) c

#print axioms continuous_evaluation_equilibrium
#print axioms brouwer_fixed_point
end KM.FeedbackExistence
