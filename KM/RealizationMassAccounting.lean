import KM.GoodTypes
import KM.Parameters

/-! Finite marginal and output-mass accounting, TeX 1475–1491, 926–934.
The common prior may correlate every player's types.  The final theorem
uses the actual strategy-independent good sets and finite noise prior. -/
noncomputable section
namespace KM.RealizationMassAccounting
open scoped BigOperators
variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Fintype (T i)]
local instance massDecidableEq (U : Type*) : DecidableEq U := Classical.decEq U
local instance massDecidable (P : Prop) : Decidable P := Classical.propDecidable P

theorem marginal_sum_on (p : DiscreteProb (∀ i, T i)) (i : I) (S : Set (T i)) :
    (∑ ti, if ti ∈ S then typeMarginal I p i ti else 0) =
      p.eventMass {t | t i ∈ S} := by
  unfold typeMarginal DiscreteProb.eventMass
  simp only [tsum_fintype, Set.mem_setOf_eq]
  calc
    _ = ∑ ti, ∑ t, if t i = ti then (if ti ∈ S then p t else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro ti _
      by_cases ht : ti ∈ S <;> simp [ht]
    _ = ∑ t, ∑ ti, if t i = ti then (if ti ∈ S then p t else 0) else 0 :=
      Finset.sum_comm
    _ = _ := by simp

theorem marginal_total (p : DiscreteProb (∀ i, T i)) (i : I) :
    (∑ ti, typeMarginal I p i ti) = 1 := by
  simpa [DiscreteProb.eventMass,tsum_fintype,p.finite_total] using
    marginal_sum_on p i Set.univ

theorem finite_eventMass_mono {Ω : Type} [Fintype Ω] (p : DiscreteProb Ω)
    {S R : Set Ω} (h : S ⊆ R) : p.eventMass S ≤ p.eventMass R := by
  unfold DiscreteProb.eventMass
  simp only [tsum_fintype]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : t ∈ S
  · simp [ht,h ht]
  · simp only [if_neg ht]
    split_ifs <;> simp [p.nonneg]

def allGood (S : ∀ i, Set (T i)) : Set (∀ i, T i) := {t | ∀ i, t i ∈ S i}

theorem bad_marginal_le_of_allGood (p : DiscreteProb (∀ i, T i))
    (S : ∀ i, Set (T i)) {ε : ℝ} (h : 1-ε ≤ p.eventMass (allGood S)) (i : I) :
    (∑ ti, if ti ∉ S i then typeMarginal I p i ti else 0) ≤ ε := by
  have heq := marginal_sum_on p i (S i)ᶜ
  simp only [Set.mem_compl_iff] at heq
  have hs : {t | t i ∈ (S i)ᶜ} ⊆ (allGood S)ᶜ := by
    intro t ht hg
    exact ht (hg i)
  have hm := finite_eventMass_mono p hs
  rw [GoodTypes.finite_complement_mass] at hm
  simp only [Set.mem_compl_iff] at hm
  exact heq.le.trans (hm.trans (by linarith))

/-- One output for each good type, and one per non-reference action of
each bad type. All masses here are raw masses, before normalization. -/
def outputMass (p : DiscreteProb (∀ i, T i)) (S : ∀ i, Set (T i))
    (actionCard : I → ℕ) (lam : ℝ) : ℝ :=
  ∑ i, (lam*(∑ ti, if ti ∈ S i then typeMarginal I p i ti else 0) +
    ((actionCard i : ℝ)-1)*(∑ ti, if ti ∉ S i then typeMarginal I p i ti else 0))

theorem outputMass_bound (p : DiscreteProb (∀ i, T i)) (S : ∀ i, Set (T i))
    (actionCard : I → ℕ) {m : ℕ} (hcard : ∀ i, 1 ≤ actionCard i ∧ actionCard i ≤ m)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (hgood : 1-ε ≤ p.eventMass (allGood S)) :
    outputMass p S actionCard lam ≤
      (Fintype.card I : ℝ)*lam + (Fintype.card I : ℝ)*((m : ℝ)-1)*ε := by
  have hterm (i : I) :
      lam*(∑ ti, if ti ∈ S i then typeMarginal I p i ti else 0) +
        ((actionCard i : ℝ)-1)*(∑ ti, if ti ∉ S i then typeMarginal I p i ti else 0) ≤
      lam + ((m : ℝ)-1)*ε := by
    have hg := p.eventMass_le_one {t | t i ∈ S i}
    rw [← marginal_sum_on p i (S i)] at hg
    have hb := bad_marginal_le_of_allGood p S hgood i
    have hc0 : 0 ≤ (actionCard i : ℝ)-1 := by
      have hc1 : (1 : ℝ) ≤ actionCard i := by exact_mod_cast (hcard i).1
      linarith
    have hc : (actionCard i : ℝ)-1 ≤ (m : ℝ)-1 := by
      exact sub_le_sub_right (by exact_mod_cast (hcard i).2) 1
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hg hlam)
      ((mul_le_mul_of_nonneg_left hb hc0).trans (mul_le_mul_of_nonneg_right hc hε))
  calc
    outputMass p S actionCard lam ≤ ∑ _i : I, (lam + ((m : ℝ)-1)*ε) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem outputMass_bound_KD (p : DiscreteProb (∀ i, T i)) (S : ∀ i, Set (T i))
    (actionCard : I → ℕ) {m : ℕ} (hcard : ∀ i, 1 ≤ actionCard i ∧ actionCard i ≤ m)
    {C κ ε : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hgood : 1-ε ≤ p.eventMass (allGood S)) :
    outputMass p S actionCard (2*C*κ) ≤
      realizationD (Fintype.card I) C *κ + (realizationK (Fintype.card I) m-1)*ε := by
  have h := outputMass_bound p S actionCard hcard (by positivity : 0 ≤ 2*C*κ) hε hgood
  convert h using 1 <;> simp only [realizationD,realizationK] <;> ring

/-- Normalizing a retained good-state mass loses at most the added raw
mass. The statement also covers zero added mass and ε greater than one. -/
theorem normal_mass_normalization {ε Λ : ℝ} (hε : 0 ≤ ε) (hΛ : 0 ≤ Λ) :
    1-ε-Λ ≤ (1-ε)/(1+Λ) := by
  apply (le_div_iff₀ (by positivity : 0 < 1+Λ)).mpr
  nlinarith [mul_nonneg hε hΛ,sq_nonneg Λ]

theorem normal_mass_KD {n m : ℕ} {C κ ε τ Λ : ℝ}
    (hε : 0 ≤ ε) (hΛ : 0 ≤ Λ)
    (hadded : Λ ≤ realizationD n C*κ + (realizationK n m-1)*ε + τ) :
    1-(realizationK n m*ε + realizationD n C*κ + τ) ≤ (1-ε)/(1+Λ) := by
  have h := normal_mass_normalization hε hΛ
  linarith

/-- The constants are applied to the actual prefix prior and the actual
good sets; the probability estimate is not a theorem input. -/
theorem actual_noise_outputMass_bound {D : Type} [Fintype D] {N : ℕ} (hN : 0 < N)
    (actionCard : I → ℕ) {m : ℕ} (hcard : ∀ i, 1 ≤ actionCard i ∧ actionCard i ≤ m)
    {C κ L ν s : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hν : 0 ≤ ν) (hs : 0 < s) :
    outputMass (NoisePrior.prior (I := I) (D := D) N hN)
      (fun _ => GoodTypes.goodSet L ν s) actionCard (2*C*κ) ≤
      realizationD (Fintype.card I) C*κ + (realizationK (Fintype.card I) m-1)*
        badTypeBound (Fintype.card I) L ν (Fintype.card D) s := by
  apply outputMass_bound_KD _ _ _ hcard hC hκ
    (badTypeBound_nonneg hL hν hs)
  exact GoodTypes.allGood_mass_ge hN L ν s hL hν hs

#print axioms actual_noise_outputMass_bound
#print axioms normal_mass_KD
end KM.RealizationMassAccounting
