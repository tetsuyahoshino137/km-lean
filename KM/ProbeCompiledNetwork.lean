import KM.ProbeReadVector

noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators NNReal
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeCompiledIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeCompiledPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p


variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (Chigh : A C) (Q : ℕ)

def compiledSpecification (e : Circuit.Expr (Coordinate O A R)) :
    ManyGateNetwork.Specification (InputTypes O A R Q) A R (Fintype.card e.Node) :=
  Circuit.toMany e.compile (readWeights p hO R C hRC Chigh Q)

variable (recipient : O R) (g : BaseGame I A) (e : Circuit.Expr (Coordinate O A R))
  (Rhigh Rlow : A R) (Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)

/-- Compilation, physical read coefficients, and actual equilibrium incentive
calculations are connected in the same elaboration. -/
theorem every_bne_compiled_output (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (σ : (game p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy) (hσ : (game p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).IsBNE σ) :
    σ C (nodeType p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv e.outputIndex) Chigh =
      clip01 (e.eval (readVector p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ)) := by
  have he := congrFun (every_bne_evaluates p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv hR hC σ hσ) e.outputIndex
  rw [compiledSpecification, Circuit.compile_many_output] at he
  exact he

/-- The expression is fixed before Q; its Lipschitz constant controls every
allowed resolution of every probe tie in the actual game. -/
theorem every_bne_compiled_error (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow) (hQ : 0 < Q)
    {L : ℝ≥0} (hL : LipschitzWith L e.eval)
    (σ : (game p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy) (hσ : (game p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).IsBNE σ) :
    |σ C (nodeType p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv e.outputIndex) Chigh-
      clip01 (e.eval (originalVector p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ))| ≤ (L : ℝ)/Q := by
  rw [every_bne_compiled_output p hO R C hRC Chigh Q recipient g e Rhigh Rlow Clow fillerAction ρ varpi hρ hv hR hC σ hσ]
  have hlip : LipschitzWith L (fun x => clip01 (e.eval x)) :=
    (hL.min_const 1).const_max 0
  have hpoint := hlip.dist_le_mul (readVector p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ) (originalVector p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ)
  rw [Real.dist_eq, dist_eq_norm] at hpoint
  apply hpoint.trans
  simpa only [div_eq_mul_inv, one_mul] using
    mul_le_mul_of_nonneg_left (every_bne_read_error p hO R C hRC recipient e.outputIndex g (compiledSpecification p hO R C hRC Chigh Q e) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv hC hQ σ hσ) L.coe_nonneg

#print axioms every_bne_compiled_output
#print axioms every_bne_compiled_error
end KM.ProbeNetwork
