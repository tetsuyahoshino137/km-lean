import KM.ActiveConstraints

/-! Extraction of a finite independent active-row subsystem. -/

noncomputable section
open scoped BigOperators
open Submodule

namespace KM.Geometry

/-- Normalization together with a family of row evaluations spans the full
dual whenever their common kernel is zero. -/
theorem normalized_rows_span_dual {n : ℕ} {α : Type*} [Finite α]
    (rows : α → Fin (n + 1) → ℝ)
    (htotal : ∀ u : Fin (n + 1) → ℝ, (∑ c, u c) = 0 →
      (∀ a, dotProduct (rows a) u = 0) → u = 0) :
    Submodule.span ℝ (Set.range (fun a : Option α =>
      dotProductEquiv ℝ (Fin (n + 1)) (a.elim (fun _ => 1) rows))) = ⊤ := by
  let L : Option α → Module.Dual ℝ (Fin (n + 1) → ℝ) :=
    fun a => dotProductEquiv ℝ (Fin (n + 1)) (a.elim (fun _ => 1) rows)
  have hker : (⨅ a, LinearMap.ker (L a)) = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    change u = 0
    have he : ∀ a, L a u = 0 := by simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using hu
    apply htotal u
    · simpa [L, dotProductEquiv, dotProduct] using he none
    · intro a
      exact he (some a)
  apply top_unique
  intro f hf
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  rw [hker]
  exact bot_le

/-- From a normalized point annihilated by `rows`, and trivial common
normalization/row kernel, select exactly `n` original rows which together
with normalization form an invertible `(n+1)` by `(n+1)` matrix. -/
theorem normalized_row_basis_exists {n : ℕ} {α : Type*} [Finite α]
    (rows : α → Fin (n + 1) → ℝ) (q : Fin (n + 1) → ℝ)
    (hq : ∑ c, q c = 1) (hrows : ∀ a, dotProduct (rows a) q = 0)
    (htotal : ∀ u : Fin (n + 1) → ℝ, (∑ c, u c) = 0 →
      (∀ a, dotProduct (rows a) u = 0) → u = 0) :
    ∃ a : Fin n → α,
      Matrix.det (Fin.cons (fun _ => 1) (fun i => rows (a i))) ≠ 0 := by
  classical
  let normal : Module.Dual ℝ (Fin (n + 1) → ℝ) :=
    dotProductEquiv ℝ (Fin (n + 1)) (fun _ => 1)
  let v : α → Module.Dual ℝ (Fin (n + 1) → ℝ) :=
    fun a => dotProductEquiv ℝ (Fin (n + 1)) (rows a)
  let ev : Module.Dual ℝ (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => f q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hspanle : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact hrows a
  have hnormal : normal ∉ Submodule.span ℝ (Set.range v) := by
    intro h
    have hn := hspanle h
    change dotProduct (fun _ => 1) q = 0 at hn
    simp [dotProduct, hq] at hn
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ v
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  let L : Option κ → Module.Dual ℝ (Fin (n + 1) → ℝ) :=
    fun o => o.elim normal (v ∘ a)
  have hliL : LinearIndependent ℝ L := by
    apply linearIndependent_option.mpr
    constructor
    · exact hli
    · change normal ∉ Submodule.span ℝ (Set.range (v ∘ a))
      rwa [hspan]
  have hspanL : Submodule.span ℝ (Set.range L) = ⊤ := by
    rw [Option.range_eq, Submodule.span_insert]
    change Submodule.span ℝ {normal} ⊔ Submodule.span ℝ (Set.range (v ∘ a)) = ⊤
    rw [hspan]
    have h := normalized_rows_span_dual rows htotal
    rw [Option.range_eq, Submodule.span_insert] at h
    exact h
  let basis := Module.Basis.mk hliL hspanL.ge
  have hcardAll := Module.finrank_eq_card_basis basis
  have hcard : Fintype.card κ = n := by
    simp only [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_option] at hcardAll
    omega
  let eκ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin (n + 1) ≃ Option κ := (finSuccEquiv n).trans (Equiv.optionCongr eκ)
  have hliRows : LinearIndependent ℝ (Fin.cons (fun _ : Fin (n + 1) => (1 : ℝ))
      (fun i : Fin n => rows (a (eκ i)))) := by
    apply LinearIndependent.of_comp (dotProductEquiv ℝ (Fin (n + 1))).toLinearMap
    convert hliL.comp e e.injective using 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  refine ⟨fun i => a (eκ i), ?_⟩
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hliRows))

#print axioms normalized_row_basis_exists

end KM.Geometry
