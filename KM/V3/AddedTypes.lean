import KM.V3.ThresholdResponse
import KM.V3.ThresholdGrid

noncomputable section
namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

/-- Lemma F. The comparison types first determine the responses of threshold
types off ties. Midpoint cells that meet a threshold account for the TV error. -/
theorem addedTypesStatement_proved : D.AddedTypesStatement := by
  intro h σ hσ
  refine ⟨D.commitment_of_bne h σ hσ, D.compare_of_bne h σ hσ, D.threshold_of_bne h σ hσ, ?_⟩
  intro x i j hj
  exact D.phiHat_bound_of_threshold σ x i j hj (D.threshold_of_bne h σ hσ x i j hj)

end KM.V3.Prior.Data
