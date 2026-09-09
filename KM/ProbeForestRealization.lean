import KM.ProbeScalarRealization
import KM.CircuitForestApproximation

noncomputable section
namespace KM.ProbeNetwork
open scoped BigOperators NNReal
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeForestIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeForestPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p


variable (p : DiscreteProb (∀ i, O i)) (hO : ManyGateNetwork.PositiveOriginalMarginals p)
  (R C : I) (hRC : R ≠ C) (Chigh : A C) (Q : ℕ) (recipient : O R) (g : BaseGame I A)
  {K : ℕ} (e : Fin K → Circuit.Expr (Coordinate O A R))
  (Rhigh Rlow : A R) (Clow : A C) (fillerAction : ∀ i, A i)
  (ρ varpi : ℝ) (hρ : 0 < ρ) (hv : 0 < varpi)

/-- Every packed expression is evaluated in the one common game, under its
one actual strategy and all possible resolutions of probe ties. -/
theorem every_bne_packed_output (hR : Rhigh ≠ Rlow) (hC : Chigh ≠ Clow)
    (σ : (game p hO R C hRC recipient (Circuit.pack e).outputIndex g (compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).Strategy) (hσ : (game p hO R C hRC recipient (Circuit.pack e).outputIndex g (compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv).IsBNE σ) (l : Fin K) :
    σ C (nodeType p hO R C hRC recipient (Circuit.pack e).outputIndex g (compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv (Circuit.packedIndex e l)) Chigh =
      clip01 ((e l).eval (readVector p hO R C hRC recipient (Circuit.pack e).outputIndex g (compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv σ)) := by
  have he := congrFun (every_bne_evaluates p hO R C hRC recipient (Circuit.pack e).outputIndex g (compiledSpecification p hO R C hRC Chigh Q (Circuit.pack e)) Rhigh Rlow Chigh Clow fillerAction ρ varpi hρ hv hR hC σ hσ) (Circuit.packedIndex e l)
  rw [compiledSpecification, Circuit.toMany_eval, Circuit.packed_eval] at he
  exact he

#print axioms every_bne_packed_output
end KM.ProbeNetwork
