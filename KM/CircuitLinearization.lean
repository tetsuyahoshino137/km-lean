import KM.CircuitApproximation
import Mathlib.Data.Finset.Sort

/-! Affine arithmetic is expanded into coefficients. A clip is the only point
where a preceding gate value is read, so no unbounded intermediate is clipped. -/
noncomputable section
namespace KM.Circuit
open scoped BigOperators
variable {P : Type} [Fintype P]
local instance compilerExprDecidableEq : DecidableEq (Expr P) := Classical.decEq _
local instance compilerInputDecidableEq : DecidableEq P := Classical.decEq _

def Expr.depth : Expr P → ℕ
  | .const _ => 0
  | .input _ => 0
  | .add e f => max e.depth f.depth+1
  | .scale _ e => e.depth+1
  | .clip e => e.depth+1

def Expr.subterms : Expr P → Finset (Expr P)
  | e@(.const _) => {e}
  | e@(.input _) => {e}
  | e@(.add f h) => insert e (f.subterms ∪ h.subterms)
  | e@(.scale _ f) => insert e f.subterms
  | e@(.clip f) => insert e f.subterms

@[simp] theorem Expr.mem_subterms (e : Expr P) : e ∈ e.subterms := by
  cases e <;> simp [Expr.subterms]

theorem Expr.subterms_trans {e d : Expr P} (h : d ∈ e.subterms) : d.subterms ⊆ e.subterms := by
  induction e with
  | const a =>
      have hd : d=Expr.const a := by simpa [Expr.subterms] using h
      subst d
      exact Finset.Subset.refl _
  | input p =>
      have hd : d=Expr.input p := by simpa [Expr.subterms] using h
      subst d
      exact Finset.Subset.refl _
  | add e f he hf =>
      simp only [Expr.subterms, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact Finset.Subset.refl _
      · exact (he h).trans (by intro x hx; simp [Expr.subterms, hx])
      · exact (hf h).trans (by intro x hx; simp [Expr.subterms, hx])
  | scale a e he =>
      simp only [Expr.subterms, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact Finset.Subset.refl _
      · exact (he h).trans (Finset.subset_insert _ _)
  | clip e he =>
      simp only [Expr.subterms, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact Finset.Subset.refl _
      · exact (he h).trans (Finset.subset_insert _ _)

def Expr.affineBias : Expr P → ℝ
  | .const a => a
  | .input _ => 0
  | .add e f => e.affineBias+f.affineBias
  | .scale a e => a*e.affineBias
  | .clip _ => 0

def Expr.inputCoefficient : Expr P → P → ℝ
  | .const _, _ => 0
  | .input p, q => if q=p then 1 else 0
  | .add e f, q => e.inputCoefficient q+f.inputCoefficient q
  | .scale a e, q => a*e.inputCoefficient q
  | .clip _, _ => 0

def Expr.nodeCoefficient : Expr P → Expr P → ℝ
  | .const _, _ => 0
  | .input _, _ => 0
  | .add e f, d => e.nodeCoefficient d+f.nodeCoefficient d
  | .scale a e, d => a*e.nodeCoefficient d
  | .clip e, d => if d=e then 1 else 0

/-- Every nonzero wire points to a strictly smaller syntax depth. -/
theorem Expr.nodeCoefficient_depth {e d : Expr P} (h : e.nodeCoefficient d ≠ 0) :
    d.depth < e.depth := by
  induction e with
  | const a => simp [Expr.nodeCoefficient] at h
  | input p => simp [Expr.nodeCoefficient] at h
  | add e f he hf =>
      have hd := lt_add_one (max e.depth f.depth)
      by_cases h1 : e.nodeCoefficient d = 0
      · have h2 : f.nodeCoefficient d ≠ 0 := by simpa [Expr.nodeCoefficient, h1] using h
        exact (lt_of_lt_of_le (hf h2) (le_max_right _ _)).trans hd
      · exact (lt_of_lt_of_le (he h1) (le_max_left _ _)).trans hd
  | scale a e he =>
      exact (he (right_ne_zero_of_mul (by simpa [Expr.nodeCoefficient] using h))).trans (Nat.lt_succ_self _)
  | clip e he =>
      by_cases hd : d=e
      · subst d; exact Nat.lt_succ_self _
      · simp [Expr.nodeCoefficient, hd] at h

/-- Exact expansion on all real inputs; stored node d means clip(eval d). -/
theorem Expr.affine_expansion (e : Expr P) (S : Finset (Expr P)) (hs : e.subterms ⊆ S)
    (x : P → ℝ) :
    e.eval x = e.affineBias + (∑ p, e.inputCoefficient p*x p) +
      ∑ d ∈ S, e.nodeCoefficient d*clip01 (d.eval x) := by
  induction e with
  | const a => simp [Expr.eval, Expr.affineBias, Expr.inputCoefficient, Expr.nodeCoefficient]
  | input p => simp [Expr.eval, Expr.affineBias, Expr.inputCoefficient, Expr.nodeCoefficient]
  | add e f he hf =>
      have hse : e.subterms ⊆ S := (by intro d hd; simp [Expr.subterms, hd] : e.subterms ⊆ (e.add f).subterms).trans hs
      have hsf : f.subterms ⊆ S := (by intro d hd; simp [Expr.subterms, hd] : f.subterms ⊆ (e.add f).subterms).trans hs
      simp only [Expr.eval, Expr.affineBias, Expr.inputCoefficient, Expr.nodeCoefficient,
        add_mul, Finset.sum_add_distrib]
      rw [he hse, hf hsf]
      ring
  | scale a e he =>
      have hse : e.subterms ⊆ S := (Finset.subset_insert _ _).trans hs
      simp only [Expr.eval, Expr.affineBias, Expr.inputCoefficient, Expr.nodeCoefficient,
        mul_assoc, ← Finset.mul_sum]
      rw [he hse]
      ring
  | clip e he =>
      have hmem : e ∈ S := hs (by simp [Expr.subterms])
      simp [Expr.eval, Expr.affineBias, Expr.inputCoefficient, Expr.nodeCoefficient, hmem]

#print axioms Expr.affine_expansion
end KM.Circuit
