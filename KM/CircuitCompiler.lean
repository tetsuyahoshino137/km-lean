import KM.CircuitLinearization
import KM.GateNetworkEvaluation
import Mathlib.Data.Prod.Lex

/-! A concrete finite coefficient table compiling an affine/clip expression.
Its strictly forward order is constructed from syntax depth. -/
noncomputable section
namespace KM.Circuit
open scoped BigOperators
variable {P : Type} [Fintype P]
local instance compilerPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Expr.Node (e : Expr P) : Type := {d : Expr P // d ∈ e.subterms}
instance Expr.nodeFintype (e : Expr P) : Fintype e.Node := Finset.Subtype.fintype e.subterms

instance Expr.nodeLinearOrder (e : Expr P) : LinearOrder e.Node :=
  LinearOrder.lift' (fun d : e.Node => toLex (d.val.depth, Fintype.equivFin e.Node d)) (by
    intro d f h
    apply (Fintype.equivFin e.Node).injective
    exact congrArg (fun x : ℕ ×ₗ Fin (Fintype.card e.Node) => (ofLex x).2) h)

def Expr.nodeEnumeration (e : Expr P) : Fin (Fintype.card e.Node) ≃o e.Node :=
  Fintype.orderIsoFinOfCardEq _ rfl

def Expr.outputIndex (e : Expr P) : Fin (Fintype.card e.Node) :=
  e.nodeEnumeration.symm ⟨e, e.mem_subterms⟩

/-- A node indexed by d stores clip(d). Only clip occurrences in d's affine
expansion have incoming wires; arithmetic is absorbed into coefficients. -/
def Expr.compile (e : Expr P) : GateNetwork.Specification P Unit (Fintype.card e.Node) where
  input n p _ := (e.nodeEnumeration n).val.inputCoefficient p
  bias n := (e.nodeEnumeration n).val.affineBias
  coefficient n j := (e.nodeEnumeration n).val.nodeCoefficient (e.nodeEnumeration j).val

theorem Expr.compile_strictly_forward (e : Expr P) (n j : Fin (Fintype.card e.Node))
    (h : e.compile.coefficient n j ≠ 0) : j < n := by
  apply e.nodeEnumeration.lt_iff_lt.mp
  change toLex ((e.nodeEnumeration j).val.depth, Fintype.equivFin e.Node (e.nodeEnumeration j)) <
    toLex ((e.nodeEnumeration n).val.depth, Fintype.equivFin e.Node (e.nodeEnumeration n))
  exact Prod.Lex.left _ _ (Expr.nodeCoefficient_depth h)

theorem Expr.compile_wire (e : Expr P) (n j : Fin (Fintype.card e.Node)) :
    e.compile.wire n j = e.compile.coefficient n j := by
  unfold GateNetwork.Specification.wire
  by_cases h : e.compile.coefficient n j = 0
  · simp [h]
  · simp [e.compile_strictly_forward n j h]

theorem Expr.sum_nodeEnumeration (e : Expr P) (f : Expr P → ℝ) :
    (∑ n : Fin (Fintype.card e.Node), f (e.nodeEnumeration n).val) = ∑ d ∈ e.subterms, f d := by
  calc
    _ = ∑ d : e.Node, f d.val := e.nodeEnumeration.toEquiv.sum_comp _
    _ = _ := Finset.sum_coe_sort _ _

/-- Every compiled node computes its specified clipped subexpression for all
real input vectors. No input range hypothesis is required. -/
theorem Expr.compile_eval (e : Expr P) (x : P → ℝ) :
    e.compile.eval (fun p _ => x p) =
      fun n => clip01 ((e.nodeEnumeration n).val.eval x) := by
  symm
  apply e.compile.eq_eval_of_gate_equations
  intro n
  congr 1
  unfold GateNetwork.Specification.affineInput
  simp_rw [e.compile_wire]
  simp only [Expr.compile, Fintype.sum_unique]
  rw [e.sum_nodeEnumeration (fun d => (e.nodeEnumeration n).val.nodeCoefficient d * clip01 (d.eval x))]
  have he := (e.nodeEnumeration n).val.affine_expansion e.subterms
    (Expr.subterms_trans (e.nodeEnumeration n).property) x
  linarith

theorem Expr.compile_output (e : Expr P) (x : P → ℝ) :
    e.compile.eval (fun p _ => x p) e.outputIndex = clip01 (e.eval x) := by
  rw [e.compile_eval]
  simp [Expr.outputIndex]

/-- A finite forward clipped-affine network exactly realizes the final
clipping of any affine/clip expression, including unbounded intermediates. -/
theorem exists_compiled_network (e : Expr P) :
    ∃ (M : ℕ) (last : Fin M) (N : GateNetwork.Specification P Unit M),
      (∀ n j, N.coefficient n j ≠ 0 → j < n) ∧
      ∀ x : P → ℝ, N.eval (fun p _ => x p) last = clip01 (e.eval x) :=
  ⟨Fintype.card e.Node, e.outputIndex, e.compile,
    e.compile_strictly_forward, e.compile_output⟩

#print axioms exists_compiled_network
#print axioms Expr.compile_eval
end KM.Circuit
