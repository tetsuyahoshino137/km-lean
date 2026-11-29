import KM.V3.AddedTypes
import KM.V3.SmallPayoffs
import KM.V3.LargePayoffs
import KM.V3.PayoffContributions
import KM.V3.PayoffCombination

namespace KM.V3.Prior.Data
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem largeErrorStatement_proved : D.LargeErrorStatement :=
  D.largeError_of_added D.addedTypesStatement_proved

theorem combinedContributionStatement_proved : D.CombinedContributionStatement :=
  D.combinedContribution_of_components D.smallContributionStatement_proved
    D.largeContributionStatement_proved D.largeErrorStatement_proved

theorem signalContributionStatement_proved : D.SignalContributionStatement :=
  D.signalContribution_of_added D.addedTypesStatement_proved

/-- Lemma G. Add the two full-path conditional expectations, the comparison
component and the private-signal component of the interim payoff numerator. -/
theorem originalPayoffsStatement_proved : D.OriginalPayoffsStatement :=
  D.originalPayoffs_of_components D.combinedContributionStatement_proved
    D.comparisonContributionStatement_proved D.signalContributionStatement_proved

end KM.V3.Prior.Data
