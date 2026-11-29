import KM.V3.SmallNoise
import KM.V3.Threshold
import KM.V3.RuleAverages

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Geometry

variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)]

theorem cum_mem_unit (j : I) {μ : A j → ℝ} (hμ : IsProbability μ) (l : Cut A j) :
    cum j μ l ∈ Set.Icc 0 1 := by
  unfold cum
  constructor
  · exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hμ.1 a]
  · rw [← hμ.2]
    exact Finset.sum_le_sum fun a _ => by split_ifs <;> simp [hμ.1 a]

theorem cum_monotone (j : I) {μ : A j → ℝ} (hμ : IsProbability μ) :
    Monotone (cum j μ) := by
  intro l l' hll
  unfold cum
  apply Finset.sum_le_sum
  intro a _
  by_cases h : first j l a
  · have h' : first j l' a := le_trans h hll
    simp [h, h']
  · simp only [h, if_false]
    split_ifs <;> simp [hμ.1 a]

theorem cum_mixture (j : I) (b : ℝ) (μ β : A j → ℝ) (l : Cut A j) :
    cum j (fun a => (1-b)*μ a + b*β a) l = (1-b)*cum j μ l + b*cum j β l := by
  unfold cum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

end KM.V3.Geometry

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem mixture_of_bias
    (hbias : ∀ (x : D.Small) (j : I),
      IsProbability (biasMass D.b D.nu x.val j) ∧
      ∀ l, cum j (biasMass D.b D.nu x.val j) l = bias D.b D.nu x.val j l) :
    D.MixtureStatement := by
  intro x j σ
  let μ := D.averageAction σ x.val j
  let β := biasMass D.b D.nu x.val j
  let m := fun a => (1 - D.b) * μ a + D.b * β a
  have hμ : IsProbability μ := D.averageAction_isProbability σ x.val j
  obtain ⟨hβ, hβcdf⟩ := hbias x j
  have hm : IsProbability m := by
    constructor
    · intro a
      have hmb : 0 ≤ 1 - D.b := by linarith [D.b_lt_half]
      exact add_nonneg (mul_nonneg hmb (hμ.1 a)) (mul_nonneg D.b_pos.le (hβ.1 a))
    · simp [m, Finset.sum_add_distrib, ← Finset.mul_sum, hμ.2, β, hβ.2]
  have he (l : Cut A j) : theta D.b (D.X σ x.val) j l = cum j m l := by
    rw [cum_mixture, hβcdf]
    have hz := D.Z_eq_cumulative σ x.val ⟨j,l⟩
    simp only [theta, X, bias, μ] at *
    rw [← hz]
    field_simp [D.b_pos.ne']
    ring
  have hc := phi_cumulative D.b (D.X σ x.val) j
    (fun l => (he l).symm ▸ cum_mem_unit j hm l)
    (fun l l' h => by simpa only [he] using cum_monotone j hm h)
  have hφ := phi_probability D.b (D.X σ x.val) j (by have := D.hA j; omega)
  have hmφ := cum_injective j hφ hm fun l => (hc l).trans (he l)
  exact congrFun hmφ

theorem bias_probability (x : D.Small) (j : I) : IsProbability (biasMass D.b D.nu x.val j) := by
  have hν : 0 ≤ D.nu := by unfold nu Geometry.nu; positivity
  exact (smallNoise_bias D.b D.nu D.b_pos (by linarith [D.b_lt_half]) hν
    x.val x.property j (by have := D.hA j; omega)).1

theorem mixtureStatement_proved : D.MixtureStatement :=
  D.mixture_of_bias fun x j => ⟨D.bias_probability x j, bias_cum_cut D.b D.nu x.val j⟩

end KM.V3.Prior.Data
