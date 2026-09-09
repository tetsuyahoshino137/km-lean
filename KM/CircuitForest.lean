import KM.CircuitCompiler

/-! Several expressions share one actual coefficient table; no equilibrium
selection is used to combine their outputs. -/
noncomputable section
namespace KM.Circuit
variable {P : Type} [Fintype P]
local instance forestPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def pack : {K : ℕ} → (Fin K → Expr P) → Expr P
  | 0, _ => .const 0
  | _+1, e => .add (e 0) (pack (fun j => e j.succ))

theorem mem_pack {K : ℕ} (e : Fin K → Expr P) (j : Fin K) :
    e j ∈ (pack e).subterms := by
  induction K with
  | zero => exact Fin.elim0 j
  | succ K ih =>
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [pack, Expr.subterms]
      · have hk := ih (fun l => e l.succ) k
        simp only [pack, Expr.subterms, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr hk)

def packedIndex {K : ℕ} (e : Fin K → Expr P) (j : Fin K) :
    Fin (Fintype.card (pack e).Node) := (pack e).nodeEnumeration.symm ⟨e j, mem_pack e j⟩

theorem packed_eval {K : ℕ} (e : Fin K → Expr P) (x : P → ℝ) (j : Fin K) :
    (pack e).compile.eval (fun p _ => x p) (packedIndex e j) = clip01 ((e j).eval x) := by
  rw [(pack e).compile_eval]
  simp [packedIndex]

#print axioms packed_eval
end KM.Circuit
