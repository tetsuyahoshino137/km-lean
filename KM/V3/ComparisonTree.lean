import KM.V3.ComparisonTargets

noncomputable section

open scoped BigOperators
open Classical

namespace KM.V3.Comparison

variable {D U : Type} [Fintype D] [Fintype U]

def completions {N J k : ℕ} (hk : k ≤ N) (ξ : History D J k) : Finset (History D J N) :=
  Finset.univ.filter fun ω => «prefix» hk ω = ξ

theorem completions_card {N J k : ℕ} (hk : k ≤ N) (ξ : History D J k) :
    (completions hk ξ).card = (J ^ Fintype.card D) ^ (N - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  let e : {ω // ω ∈ completions hk ξ} ≃ History D J m := {
    toFun := fun ω i => ω.val (Fin.natAdd k i)
    invFun := fun η => ⟨Fin.append ξ η, by
      simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and]
      funext i
      exact Fin.append_left ξ η i⟩
    left_inv := by
      intro ω
      apply Subtype.ext
      have hω : «prefix» hk ω.val = ξ := (Finset.mem_filter.mp ω.property).2
      exact (congrArg (fun t => Fin.append t (fun i => ω.val (Fin.natAdd k i))) hω.symm).trans
        Fin.append_castAdd_natAdd
    right_inv := by intro η; funext i; exact Fin.append_right ξ η i }
  simpa [History, Noise, Fintype.card_fun, Nat.add_sub_cancel_left] using Fintype.card_congr e

theorem conditionalValue_terminal {P : Set (Vec D)} {N J : ℕ} (ν : ℝ)
    (V : Vec D → Vec U) (p : Rules P N J) (ξ : History D J N) :
    conditionalValue ν V p (le_refl N) ξ = V (partialSum ν p (le_refl N) ξ) := by
  have hs : completions (le_refl N) ξ = {ξ} := by
    ext ω
    simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rfl
  change ((completions (le_refl N) ξ).card : ℝ)⁻¹ •
    ∑ ω ∈ completions (le_refl N) ξ, V (partialSum ν p (le_refl N) ω) = _
  simp [hs]

theorem conditionalValue_norm_le (s : Data D U) {J k : ℕ} (hJ : 0 < J)
    (p : Rules s.P s.N J) (hk : k ≤ s.N) (ξ : History D J k) :
    ‖conditionalValue s.ν s.V p hk ξ‖ ≤ s.M := by
  let H := completions hk ξ
  have hH : (0 : ℝ) < H.card := by
    dsimp [H]
    rw [completions_card]
    positivity
  change ‖(H.card : ℝ)⁻¹ • ∑ ω ∈ H, s.V (partialSum s.ν p (le_refl _) ω)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hH.le), ← div_eq_inv_mul,
    div_le_iff₀ hH]
  apply (norm_sum_le _ _).trans
  simpa [mul_comm] using (Finset.sum_le_sum (s := H)
    (f := fun ω => ‖s.V (partialSum s.ν p (le_refl _) ω)‖) (g := fun _ => s.M)
    fun ω _ => s.bound_V _)

private theorem snoc_fiber {N J k : ℕ} (hk : k < N) (ξ : History D J k) (v : Noise D J) :
    completions hk (Fin.snoc ξ v) =
      (completions hk.le ξ).filter (fun ω => ω ⟨k, hk⟩ = v) := by
  ext ω
  simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    constructor
    · funext i
      simpa only [Fin.snoc_castSucc] using congrFun h i.castSucc
    · simpa only [Fin.snoc_last] using congrFun h (Fin.last k)
  · rintro ⟨ha, hb⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hb
    · simpa only [Fin.snoc_castSucc] using congrFun ha j

/-- The uniform full-path average has equally large fibers for the next noise atom. -/
theorem conditionalValue_tower {P : Set (Vec D)} {N J k : ℕ} (hJ : 0 < J) (ν : ℝ)
    (V : Vec D → Vec U) (p : Rules P N J) (hk : k < N) (ξ : History D J k) :
    conditionalValue ν V p hk.le ξ =
      gridMean (fun v => conditionalValue ν V p hk (Fin.snoc ξ v)) := by
  let H := completions hk.le ξ
  let F := fun ω => V (partialSum ν p (le_refl N) ω)
  let L := ((J : ℝ) ^ Fintype.card D)
  let n := N - (k + 1)
  have hsize : (H.card : ℝ) = L ^ (n + 1) := by
    have hh : N - k = n + 1 := by dsimp [n]; omega
    simp [H, completions_card, hh, L]
  have hchild (v : Noise D J) : ((completions hk (Fin.snoc ξ v)).card : ℝ) = L ^ n := by
    simp [completions_card, n, L]
  change (H.card : ℝ)⁻¹ • ∑ ω ∈ H, F ω = L⁻¹ • ∑ v : Noise D J,
    ((completions hk (Fin.snoc ξ v)).card : ℝ)⁻¹ • ∑ ω ∈ completions hk (Fin.snoc ξ v), F ω
  simp_rw [hchild, snoc_fiber]
  rw [← Finset.smul_sum, smul_smul, hsize, pow_succ, mul_inv_rev]
  congr 1
  symm
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) F

end KM.V3.Comparison
