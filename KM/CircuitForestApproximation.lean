import KM.CircuitForest

/-! All finitely many target functions use one common probe resolution after
the expressions have been fixed. -/
noncomputable section
namespace KM.Circuit
open scoped BigOperators NNReal
variable {P : Type} [Fintype P] {K : ℕ}

theorem exists_robust_forest (S : Set (P → ℝ)) [CompactSpace S]
    (f : Fin K → C(S, ℝ)) (hf : ∀ l x, 0 ≤ f l x ∧ f l x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : Fin K → Expr P) (Q : ℕ), 0 < Q ∧
      (∀ l y, 0 ≤ (e l).eval y ∧ (e l).eval y ≤ 1) ∧
      ∀ l (x : S) (y : P → ℝ), ‖y-x.val‖ ≤ 1/(Q : ℝ) →
        |(e l).eval y-f l x| < ε := by
  classical
  choose e L hL he hnear q hq hrobust using
    (fun l => exists_robust_expression S (f l) (hf l) hε)
  let Q := 1+∑ l, q l
  have hQ : 0 < Q := by dsimp [Q]; omega
  refine ⟨e,Q,hQ,he,?_⟩
  intro l x y hxy
  apply hrobust l x y
  apply hxy.trans
  apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (hq l))
  have hle : q l ≤ Q := by
    have h := Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    dsimp [Q]
    omega
  exact_mod_cast hle

#print axioms exists_robust_forest
end KM.Circuit
