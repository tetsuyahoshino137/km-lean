import KM.V3.DiameterOne
import KM.V3.PriorValidity

noncomputable section
namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

theorem normalStatement_proved : D.NormalStatement :=
  D.normal_of_mass D.totalMassStatement_proved (D.probLarge_eq.trans_le
    (smallNoiseStatement_proved (A := A) D.b D.hA D.b_pos D.b_lt_half
      D.N D.J D.N_pos D.J_pos).1)

theorem diameterOneStatement_proved : D.DiameterOneStatement :=
  D.diameterOne_of_mass D.totalMassStatement_proved

end KM.V3.Prior.Data
