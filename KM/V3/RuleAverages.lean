import KM.V3.PriorTargets

noncomputable section

open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

private def uniformMixture {S B : Type} [Fintype S] [Fintype B]
    (hs : 0 < Fintype.card S) (μ : S → DiscreteProb B) : DiscreteProb B := by
  let p := fun a => (∑ s, μ s a) / (Fintype.card S : ℝ)
  refine ⟨p, fun a => div_nonneg (Finset.sum_nonneg fun s _ => (μ s).nonneg a)
    (Nat.cast_nonneg _), (hasSum_fintype _).summable, ?_⟩
  dsimp only [p]
  rw [tsum_fintype, ← Finset.sum_div, Finset.sum_comm]
  simp [(μ _).finite_total, ne_of_gt hs]

omit [Fintype I] in
private theorem cum_uniformMixture {S : Type} [Fintype S] (hs : 0 < Fintype.card S)
    (i : I) (μ : S → DiscreteProb (A i)) (l : Cut A i) :
    cum i (uniformMixture hs μ).mass l = (∑ s, cum i (μ s).mass l) / Fintype.card S := by
  unfold cum uniformMixture
  have h (a : A i) :
      (if first i l a then (∑ s, μ s a) / (Fintype.card S : ℝ) else 0) =
        (∑ s, if first i l a then μ s a else 0) / Fintype.card S := by
    split_ifs <;> simp
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_comm]

theorem ruleRangeStatement_proved : D.RuleRangeStatement := by
  intro σ k ξ
  have hJ : 0 < Fintype.card (Fin D.J) := by simpa using D.J_pos
  refine ⟨fun j => uniformMixture hJ (fun s => σ j (D.orig j ⟨k, ξ, s⟩)), ?_⟩
  intro j l
  rw [cum_uniformMixture]
  simp [rule]

theorem averageAction_isProbability (σ : D.Strategy) (x : D.Full) (j : I) :
    IsProbability (D.averageAction σ x j) := by
  let S := Fin D.N × Fin D.J
  have hs : 0 < Fintype.card S := by simpa [S] using Nat.mul_pos D.N_pos D.J_pos
  let law := uniformMixture hs (fun s : S => σ j (D.orig j (D.originalAt x s.1 s.2)))
  have heq : D.averageAction σ x j = law.mass := by
    funext a
    simp [law, uniformMixture, S, Fintype.sum_prod_type, averageAction]
  rw [heq]
  exact ⟨law.nonneg, law.finite_total⟩

theorem Z_eq_cumulative (σ : D.Strategy) (x : D.Full) (c : Coord A) :
    D.Z σ x c = cum c.1 (D.averageAction σ x c.1) c.2 := by
  let S := Fin D.N × Fin D.J
  have hs : 0 < Fintype.card S := by simpa [S] using Nat.mul_pos D.N_pos D.J_pos
  let μ := fun s : S => σ c.1 (D.orig c.1 (D.originalAt x s.1 s.2))
  have heq : D.averageAction σ x c.1 = (uniformMixture hs μ).mass := by
    funext a
    simp [μ, uniformMixture, S, Fintype.sum_prod_type, averageAction]
  rw [heq, cum_uniformMixture]
  simp [S, μ, Z, rule, originalAt, Fintype.sum_prod_type, ← Finset.sum_div, div_div, mul_comm]

theorem averageRule_eq_Z (h : D.RuleRangeStatement) (σ : D.Strategy) (x : D.Full) (c : Coord A) :
    Comparison.averageRule (D.rules h σ) x c = D.Z σ x c := by
  let ev : Comparison.Vec (Coord A) →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ => ℝ) c
  change ev (Comparison.averageRule (D.rules h σ) x) = D.Z σ x c
  simp only [Comparison.averageRule, map_smul, map_sum]
  simp [ev, rules, Z, div_eq_inv_mul]

theorem chiIdentityStatement_proved : D.ChiIdentityStatement := by
  intro x j σ r l
  unfold chi X theta
  ring

end KM.V3.Prior.Data
