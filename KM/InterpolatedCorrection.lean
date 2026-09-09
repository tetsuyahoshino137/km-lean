import KM.FiniteChainCorrection

/-! Best-response and support identities for every finite chain, including
short chains. All geometric hypotheses are explicit strict-cell memberships
and proper inclusions, supplied by the proved generic neighborhood. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

theorem interpolated_correction_sign_support {m k l : ℕ} (G : PayoffMatrix m k)
    (e : Fin m → ℝ) (s : Fin l → RowLabel m k → SignType)
    (base moved : Fin l → Fin k → ℝ)
    (hb : ∀ i, base i ∈ strictSignCell G (s i))
    (hm : ∀ i, moved i ∈ strictSignCell (perturbTable G e) (s i))
    (hbc : ∀ i j, i < j → weakSignCell G (s i) ⊂ weakSignCell G (s j))
    (hmc : ∀ i j, i < j → weakSignCell (perturbTable G e) (s i) ⊂ weakSignCell (perturbTable G e) (s j))
    (w : Fin l → ℝ) (hw : IsSimplexPoint w) {lam : ℝ} (hlam : 0 < lam) :
    maximizers (interimPayoff G (mixture (weightedBelief w moved)
      (weightedBelief w (fun i => correctionAtVertex (base i) (moved i) lam)) lam)) =
        maximizers (fun a => interimPayoff G (weightedBelief w moved) a + e a) ∧
      (∀ c, weightedBelief w moved c = 0 →
        weightedBelief w (fun i => correctionAtVertex (base i) (moved i) lam) c = 0) := by
  have hsigns : ∀ i r, SignType.sign (dotProduct (evaluatedRow G r) (base i)) =
      SignType.sign (dotProduct (evaluatedRow (perturbTable G e) r) (moved i)) :=
    fun i r => ((hb i).2 r).trans ((hm i).2 r).symm
  have hq : IsSimplexPoint (weightedBelief w moved) := weightedBelief_simplex w moved hw (fun i => (hm i).1)
  constructor
  · cases l with
    | zero => simpa using hw.2
    | succ p =>
      rw [mixture_weighted_correction w base moved hlam]
      have hrow := weightedBelief_row_sign_eq G (perturbTable G e) (s (Fin.last p)) w base moved hw.1
        (chain_point_in_top_weak G s base hb hbc) (chain_point_in_top_weak (perturbTable G e) s moved hm hmc) hsigns
      have h := maximizers_eq_of_row_signs G (perturbTable G e) (weightedBelief w base) (weightedBelief w moved) hrow
      have hpay : interimPayoff (perturbTable G e) (weightedBelief w moved) =
          (fun a => interimPayoff G (weightedBelief w moved) a + e a) :=
        funext (interimPayoff_perturb G _ hq e)
      rwa [hpay] at h
  · have hsupp : ∀ i c, moved i c = 0 → base i c = 0 := by
      intro i c hc
      have h := hsigns i (Sum.inl c)
      simpa [evaluatedRow, dotProduct, hc] using h
    exact weighted_correction_support w base moved hw.1 (fun i c => (hm i).1.1 c) hsupp lam

#print axioms interpolated_correction_sign_support

end KM.Geometry
