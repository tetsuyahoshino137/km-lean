import KM.CircuitCompiler
import KM.ManyGateEvaluation

/-! Linear input substitution turns the compiled table into the exact
coefficient format of the actual arbitrary-player network. -/
noncomputable section
namespace KM.Circuit
open scoped BigOperators
variable {P I : Type} [Fintype P] [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)] {R : I} {M : ℕ}

local instance circuitManyIndexDecidableEq : DecidableEq I := Classical.decEq I

def inputTransform (w : P → (s : ManyGateNetwork.Source O R) → A s.1 → ℝ)
    (x : (s : ManyGateNetwork.Source O R) → A s.1 → ℝ) (p : P) : ℝ :=
  ∑ s, ∑ b, w p s b*x s b

def toMany (N : GateNetwork.Specification P Unit M)
    (w : P → (s : ManyGateNetwork.Source O R) → A s.1 → ℝ) :
    ManyGateNetwork.Specification O A R M where
  input n s b := ∑ p, N.input n p ()*w p s b
  bias := N.bias
  coefficient := N.coefficient

theorem toMany_affineInput (N : GateNetwork.Specification P Unit M)
    (w : P → (s : ManyGateNetwork.Source O R) → A s.1 → ℝ)
    (x : (s : ManyGateNetwork.Source O R) → A s.1 → ℝ) (z : Fin M → ℝ) (n : Fin M) :
    (toMany N w).affineInput x z n =
      N.affineInput (fun p _ => inputTransform w x p) z n := by
  classical
  unfold ManyGateNetwork.Specification.affineInput GateNetwork.Specification.affineInput
  have hwire : (toMany N w).wire = N.wire := rfl
  rw [hwire]
  congr 2
  simp only [toMany, inputTransform, Fintype.sum_unique, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  calc
    _ = ∑ s, ∑ p, ∑ b, N.input n p () * (w p s b * x s b) := by
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem toMany_eval (N : GateNetwork.Specification P Unit M)
    (w : P → (s : ManyGateNetwork.Source O R) → A s.1 → ℝ)
    (x : (s : ManyGateNetwork.Source O R) → A s.1 → ℝ) :
    (toMany N w).eval x = N.eval (fun p _ => inputTransform w x p) := by
  apply N.eq_eval_of_gate_equations
  intro n
  rw [ManyGateNetwork.Specification.eval_equation, toMany_affineInput]

theorem compile_many_output (e : Expr P)
    (w : P → (s : ManyGateNetwork.Source O R) → A s.1 → ℝ)
    (x : (s : ManyGateNetwork.Source O R) → A s.1 → ℝ) :
    (toMany e.compile w).eval x e.outputIndex = clip01 (e.eval (inputTransform w x)) := by
  rw [toMany_eval, e.compile_output]

#print axioms compile_many_output
end KM.Circuit
