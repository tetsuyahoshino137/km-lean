import KM.ProbeNetworkStates

/-! Exact probe payoff at its sole active seed state, with all fillers and
other opponents mixing arbitrarily. -/
noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeExpectedIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeExpectedPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)

private theorem opponent_constant
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (i : I) (t : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).State)
    (z : ℝ) :
    (∑ v : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).OpponentAction i,
      (∏ j : {j : I // j ≠ i}, σ j (t j) (v j))*z) = z := by
  rw [← Finset.sum_mul]
  have ht := (independentAction {j : I // j ≠ i} (fun j => A j) (fun j => σ j (t j))).finite_total
  simp only [independentAction] at ht
  rw [ht, one_mul]

theorem probeIntegrand_seed_probe
    (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy)
    (k l : ProbeSeed.Key O A R Q) (a : A C) :
    probeIntegrand p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ k a
      (seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (.inr l)) =
      if l = k then
        if a = Chigh then
          (σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R k.1) k.2.1
            -threshold R k)/ρ
        else if a = Clow then 0 else -1
      else 0 := by
  classical
  unfold probeIntegrand
  simp only [seed_probe_type, (probeType_injective p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).eq_iff]
  by_cases hlk : l = k
  · subst l
    simp only [↓reduceIte]
    simp_rw [payoff_probe_active p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv]
    by_cases hh : a = Chigh
    · subst a
      simp only [GateExtension.helperPayoff, Elaboration.insertAction, hRC, ↓reduceDIte, ↓reduceIte]
      simp only [← mul_div_assoc, ← Finset.sum_div]
      congr 1
      have h := independentAction_expectation_affine_indicator
        (fun j : {j : I // j ≠ C} => σ j
          (seedState p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (.inr k) j))
        ⟨R,hRC⟩ k.2.1 1 (-(threshold R k))
      rw [seed_probe_owner] at h
      simpa only [one_mul, ← sub_eq_add_neg] using h
    · by_cases ha : a = Clow
      · subst a
        simp [GateExtension.helperPayoff, Elaboration.insertAction, hh]
      · simp only [GateExtension.helperPayoff, Elaboration.insertAction, hh, ha, ↓reduceDIte, ↓reduceIte]
        exact opponent_constant p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ C _ (-1)
  · simp only [if_neg hlk]

end KM.ProbeNetwork
