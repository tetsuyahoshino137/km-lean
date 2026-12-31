import KM.PartB.Final
import KM.PartB.MixedProfileTargets
import KM.V3.ProductMarginal

/-! # At most one robust mixed action profile -/

noncomputable section

namespace KM.PartB

open KM.V3

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- Two mixed action profiles that induce the same action distribution are equal, because each
mixed action is a marginal of this distribution. -/
private theorem eq_of_independentAction_eq {x x' : ∀ i, DiscreteProb (A i)}
    (h : (independentAction I A x).mass = (independentAction I A x').mass) (i : I) (a : A i) :
    x i a = x' i a := by
  have hm : typeMarginal I (independentAction I A x) i a =
      typeMarginal I (independentAction I A x') i a := by
    classical
    exact congrArg (fun μ : ActionProfile I A → ℝ =>
      ∑' p : ActionProfile I A, if p i = a then μ p else 0) h
  simpa only [independentAction_marginal] using hm

/-- For elaborations with finite type spaces. -/
theorem finiteRobustMixedProfileUniqueStatement_proved :
    FiniteRobustMixedProfileUniqueStatement (I := I) (A := A) :=
  fun hI hA g hg _ _ hx hx' => eq_of_independentAction_eq
    (finiteRobustDistributionUniqueStatement_proved hI hA g hg _ _ hx hx')

/-- For elaborations with countable type spaces. -/
theorem robustMixedProfileUniqueStatement_proved :
    RobustMixedProfileUniqueStatement (I := I) (A := A) :=
  fun hI hA g hg _ _ hx hx' => eq_of_independentAction_eq
    (robustDistributionUniqueStatement_proved hI hA g hg _ _ hx hx')

end KM.PartB
