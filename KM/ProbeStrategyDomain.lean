import KM.ProbeCompiledNetwork

noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeDomainIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeDomainPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p


/-- The exact finite product of original mixed-action simplexes, written in
controller/other coordinate order. -/
def strategyDomain (O A : I → Type) [∀ i, Fintype (O i)] [∀ i, Fintype (A i)] (R : I) :
    Set (Coordinate O A R → ℝ) :=
  Set.Icc 0 1 ∩ {x | ∀ t : O R, ∑ b, x (.inl (t,b)) = 1} ∩
    {x | ∀ s : ManyGateNetwork.Source O R, ∑ b, x (.inr ⟨s,b⟩) = 1}

theorem strategyDomain_compact (R : I) : IsCompact (strategyDomain O A R) := by
  have hown : IsClosed {x : Coordinate O A R → ℝ | ∀ t : O R, ∑ b, x (.inl (t,b)) = 1} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter (fun t => isClosed_eq (by fun_prop) continuous_const)
  have hother : IsClosed {x : Coordinate O A R → ℝ | ∀ s : ManyGateNetwork.Source O R, ∑ b, x (.inr ⟨s,b⟩) = 1} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter (fun s => isClosed_eq (by fun_prop) continuous_const)
  exact isCompact_Icc.of_isClosed_subset ((isClosed_Icc.inter hown).inter hother)
    (fun _ hx => hx.1.1)

instance strategyDomainCompact (R : I) : CompactSpace (strategyDomain O A R) :=
  isCompact_iff_compactSpace.mp (strategyDomain_compact R)

variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (recipient : O R) {Q M : ℕ} (last : Fin M)
  (g : BaseGame I A) (N : ManyGateNetwork.Specification (InputTypes O A R Q) A R M)
  (Rhigh Rlow : A R) (Chigh Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)


theorem originalVector_mem (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy) :
    originalVector p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ ∈ strategyDomain O A R := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro c
    cases c with
    | inl k => exact (σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R k.1)).nonneg k.2
    | inr k => exact (σ k.1.1 (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv k.1.1 k.1.2)).nonneg k.2
  · intro c
    cases c with
    | inl k => exact (σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R k.1)).mass_le_one k.2
    | inr k => exact (σ k.1.1 (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv k.1.1 k.1.2)).mass_le_one k.2
  · intro t
    exact (σ R (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv R t)).finite_total
  · intro s
    exact (σ s.1 (originalType p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv s.1 s.2)).finite_total

def originalPoint (σ : (game p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy) : strategyDomain O A R :=
  ⟨originalVector p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ, originalVector_mem p hO R C hRC recipient last g N Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ⟩

#print axioms strategyDomain_compact
#print axioms originalVector_mem
end KM.ProbeNetwork
