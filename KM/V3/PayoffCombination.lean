import KM.V3.ProofTargets
import KM.V3.RuleIdentities
import KM.V3.ComparisonTree
import KM.V3.ComparisonComponent

noncomputable section
open Classical
open scoped BigOperators

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

private def conditionalWeight (o : D.Original) (x : D.Full) : ℝ :=
  if D.consistent x o then D.fullMass / ((D.N : ℝ) * D.J * D.refMarginal o) else 0

private theorem weight_nonneg (o : D.Original) (x : D.Full) : 0 ≤ D.conditionalWeight o x := by
  unfold conditionalWeight
  split_ifs
  · have H := D.refMarginal_pos o
    unfold fullMass
    positivity
  · exact le_rfl

private theorem weight_card (o : D.Original) :
    D.fullMass / ((D.N : ℝ)* D.J * D.refMarginal o) =
      ((Comparison.completions (N := D.N) o.1.isLt.le o.2.1).card : ℝ)⁻¹ := by
  let d := Fintype.card (Coord A)
  have he : d*D.N = d*o.1.val + d*(D.N-o.1.val) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le o.1.isLt.le]
  have hJ : (D.J : ℝ) ≠ 0 := by exact_mod_cast D.J_pos.ne'
  have hN : (D.N : ℝ) ≠ 0 := by exact_mod_cast D.N_pos.ne'
  rw [Comparison.completions_card]
  simp only [fullMass, refMarginal, Nat.cast_pow]
  change (1/(D.J : ℝ)^(d*D.N)) / (D.N*D.J*(1 / (D.N*D.J*(D.J : ℝ)^(d*o.1.val)))) =
    (((D.J : ℝ)^d)^(D.N-o.1.val))⁻¹
  rw [he, pow_add, pow_mul (D.J : ℝ) d (D.N-o.1.val)]
  field_simp

private theorem sum_weighted (o : D.Original) (z : D.Full → ℝ) :
    ∑ x, D.conditionalWeight o x * z x =
      ((Comparison.completions (N := D.N) o.1.isLt.le o.2.1).card : ℝ)⁻¹ *
        ∑ x ∈ Comparison.completions o.1.isLt.le o.2.1, z x := by
  let n := ((Comparison.completions (N := D.N) o.1.isLt.le o.2.1).card : ℝ)⁻¹
  have hs : (∑ x ∈ Comparison.completions o.1.isLt.le o.2.1, n*z x) =
      ∑ x : D.Full, if D.consistent x o then n*z x else 0 := by
    have Hset : Comparison.completions (N := D.N) o.1.isLt.le o.2.1 =
        Finset.univ.filter (fun x : D.Full => D.consistent x o) := by
      ext x
      simp only [Comparison.completions, Finset.mem_filter, Finset.mem_univ, true_and, consistent]
    rw [Hset,Finset.sum_filter]
  change _ = n*_
  rw [Finset.mul_sum,hs]
  apply Finset.sum_congr rfl
  intro x _
  unfold conditionalWeight
  split_ifs with h
  · rw [D.weight_card]
  · rw [zero_mul]

private theorem sum_weights (o : D.Original) : ∑ x, D.conditionalWeight o x = 1 := by
  have h := D.sum_weighted o (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h,Comparison.completions_card]
  have hJ := D.J_pos
  have hp : 0 < ((D.J ^ Fintype.card (Coord A)) ^ (D.N-o.1.val) : ℕ) := by positivity
  exact inv_mul_cancel₀ (by exact_mod_cast hp.ne')

private theorem conditional_payoff (hr : D.RuleRangeStatement) (σ : D.Strategy)
    (o : D.Original) (i : I) (a : A i) :
    D.originalY hr σ o i a = ∑ x, D.conditionalWeight o x * D.valueAt σ x i a := by
  rw [D.sum_weighted]
  have HX (x : D.Full) : Comparison.partialSum D.nu (D.rules hr σ) (le_refl _) x =
      WithLp.toLp 2 (D.X σ x) := by
    ext c
    exact ((D.ruleIdentitiesStatement_proved hr σ x).2.1 c)
  change (((Comparison.completions o.1.isLt.le o.2.1).card : ℝ)⁻¹ •
    ∑ x ∈ Comparison.completions o.1.isLt.le o.2.1, V D.g D.b
      (Comparison.partialSum D.nu (D.rules hr σ) (le_refl _) x)) ⟨i,a⟩ = _
  simp only [HX, PiLp.smul_apply, smul_eq_mul, valueAt]
  congr 1
  let ev : Comparison.Vec (PayCoord A) →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ => ℝ) ⟨i,a⟩
  exact map_sum ev _ _

theorem combinedContribution_of_components (h1 : D.SmallContributionStatement)
    (h2 : D.LargeContributionStatement) (hErr : D.LargeErrorStatement) :
    D.CombinedContributionStatement := by
  intro hr h σ he i o
  let w := D.conditionalWeight o
  let K := 4 * payoffBound D.g * Fintype.card (Coord A) / D.J
  have g0 : 0 ≤ payoffBound D.g := Real.sSup_nonneg (by rintro _ ⟨_,rfl⟩; exact abs_nonneg _)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  let Y := fun (x : D.Full) (a : A i) => D.valueAt σ x i a
  let Y' := fun (x : D.Large) (a : A i) => D.valueAtLarge σ x i a
  let E := fun a => ∑ x : D.Large, w x.val * (Y' x a - Y x.val a)
  let m := D.refMarginal o
  have hm : 0 < m := D.refMarginal_pos o
  have eqE (a : A i) : (∑ x : D.Large, if D.consistent x.val o then
      D.fullMass/((D.N : ℝ)*D.J*D.refMarginal o)*(Y' x a-Y x.val a) else 0) = E a := by
    unfold E w conditionalWeight
    simp only [ite_mul,zero_mul]
  have split (z : D.Full → ℝ) : (∑ x : D.Small, z x.val) + (∑ x : D.Large, z x.val) = ∑ x, z x :=
    Fintype.sum_subtype_add_sum_subtype (small D.b D.nu) z
  constructor
  · apply (pi_norm_le_iff_of_nonneg hk).mpr
    intro a
    change |∑ x : D.Large, if D.consistent x.val o then _ else 0| ≤ K
    rw [eqE]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ x : D.Large, w x.val * K := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul,abs_of_nonneg (D.weight_nonneg o x.val)]
        have HH := hErr h σ he i x
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (D.valueAtLarge σ x i-D.valueAt σ x.val i) a).trans
          (HH.1.trans HH.2)) (D.weight_nonneg o x.val)
      _ ≤ ∑ x : D.Full, w x*K := by
        rw [← split (fun x => w x*K)]
        exact le_add_of_nonneg_left (Finset.sum_nonneg (fun x _ => mul_nonneg (D.weight_nonneg o _) hk))
      _ = K := by rw [← Finset.sum_mul,D.sum_weights,one_mul]
  · intro a
    simp only [Y',Y] at eqE
    rw [h1 h σ he i o a, h2 h σ he i o a, D.conditional_payoff]
    simp only [eqE]
    have wt (x : D.Full) (z : ℝ) : (if D.consistent x o then D.fullMass/((D.N:ℝ)*D.J)*z else 0)
        = m*(w x*z) := by
      dsimp only [m,w,conditionalWeight]
      split_ifs
      · have H := (D.refMarginal_pos o).ne'
        field_simp
      · ring
    simp_rw [wt]
    rw [← Finset.mul_sum,← Finset.mul_sum,← mul_add]
    change m * _ = m * ((∑ x : D.Full, w x * Y x a) + E a)
    congr 1
    rw [← split (fun x => w x*Y x a)]
    dsimp only [E]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring

private theorem numerator_add (f g : D.Profile → ℝ) (σ : D.Strategy) (i : I) (u : D.Ty i) (a : A i) :
    D.numerator (fun t => f t+g t) σ i u a = D.numerator f σ i u a + D.numerator g σ i u a := by
  unfold numerator
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem originalPayoffs_of_components (h12 : D.CombinedContributionStatement)
    (h3 : D.ComparisonContributionStatement) (h4 : D.SignalContributionStatement) :
    D.OriginalPayoffsStatement := by
  intro hr h σ he i o
  obtain ⟨he₂,h12eq⟩ := h12 hr h σ he i o
  have h₃ := h3 h σ he i o
  have h₄ := h4 h σ he i o
  let e₂ := fun a : A i => ∑ x : D.Large, if D.consistent x.val o then
        D.fullMass / ((D.N : ℝ)*D.J*D.refMarginal o) *
          (D.valueAtLarge σ x i a-D.valueAt σ x.val i a) else 0
  let e₃ := (D.refMarginal o)⁻¹ • D.numerator D.pi3 σ i (D.orig i o)
  have hm := D.refMarginal_pos o
  have H : ‖e₃‖ ≤ payoffBound D.g * D.b / D.J := by
    rw [show ‖e₃‖ = (D.refMarginal o)⁻¹ * ‖D.numerator D.pi3 σ i (D.orig i o)‖ by
      dsimp only [e₃]
      rw [norm_smul,Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]]
    rw [← div_eq_inv_mul, div_le_iff₀ hm]
    convert h₃ using 1; ring
  refine ⟨e₂+e₃, (norm_add_le _ _).trans ?_, ?_⟩
  · change ‖e₂‖ ≤ _ at he₂
    unfold regularError
    linarith only [he₂,H, show payoffBound D.g * (4 * (Fintype.card (Coord A):ℝ)+D.b)/D.J =
      4*payoffBound D.g*Fintype.card (Coord A)/D.J+payoffBound D.g*D.b/D.J by ring]
  · intro a
    unfold pi
    rw [D.numerator_add, D.numerator_add, D.numerator_add, h12eq a, h₄ a]
    change _ = D.refMarginal o * (D.originalY hr σ o i a + D.b * signal o.2.2 * D.v i a +
      (e₂ a+(D.refMarginal o)⁻¹ * D.numerator D.pi3 σ i (D.orig i o) a))
    change D.refMarginal o * (_ + e₂ a) + _ + _ = _
    field_simp
    ring

end KM.V3.Prior.Data
