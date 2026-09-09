import KM.ChainWeights
import KM.RectangularCoordinates

/-! Uniqueness of interpolation on overlaps of face-chain simplexes. This
proves compatibility directly by induction on chain lengths, including zero
weights, without assuming a simplicial-complex intersection theorem. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

theorem face_chain_interpolation_unique {m k d : ℕ} (H : PayoffMatrix m k)
    (center : (RowLabel m k → SignType) → Fin k → ℝ)
    (f : (RowLabel m k → SignType) → Fin d → ℝ) :
    ∀ l j : ℕ,
      ∀ s : Fin l → RowLabel m k → SignType, ∀ t : Fin j → RowLabel m k → SignType,
      (∀ i, center (s i) ∈ strictSignCell H (s i)) →
      (∀ i, center (t i) ∈ strictSignCell H (t i)) →
      (∀ a b, a < b → weakSignCell H (s a) ⊂ weakSignCell H (s b)) →
      (∀ a b, a < b → weakSignCell H (t a) ⊂ weakSignCell H (t b)) →
      ∀ w : Fin l → ℝ, ∀ v : Fin j → ℝ, (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ v i) →
      (∑ i, w i) = (∑ i, v i) →
      weightedBelief w (fun i => center (s i)) = weightedBelief v (fun i => center (t i)) →
      weightedBelief w (fun i => f (s i)) = weightedBelief v (fun i => f (t i)) := by
  intro l
  induction l with
  | zero =>
    intro j s t hs ht hsc htc w v hw hv hmass heq
    have hvzero : ∀ i, v i = 0 := by
      have hsum : (∑ i, v i) = 0 := by simpa using hmass.symm
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hv i)).mp hsum i (Finset.mem_univ i)
    funext c
    simp [weightedBelief, hvzero]
  | succ l ihl =>
    intro j
    induction j with
    | zero =>
      intro s t hs ht hsc htc w v hw hv hmass heq
      have hwzero : ∀ i, w i = 0 := by
        have hsum : (∑ i, w i) = 0 := by simpa using hmass
        exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp hsum i (Finset.mem_univ i)
      funext c
      simp [weightedBelief, hwzero]
    | succ j ihj =>
      intro s t hs ht hsc htc w v hw hv hmass heq
      have hsinit : ∀ i : Fin l, center (Fin.init s i) ∈ strictSignCell H (Fin.init s i) :=
        fun i => hs i.castSucc
      have htinit : ∀ i : Fin j, center (Fin.init t i) ∈ strictSignCell H (Fin.init t i) :=
        fun i => ht i.castSucc
      have hscinit : ∀ a b : Fin l, a < b → weakSignCell H (Fin.init s a) ⊂ weakSignCell H (Fin.init s b) :=
        fun a b hab => hsc a.castSucc b.castSucc hab
      have htcinit : ∀ a b : Fin j, a < b → weakSignCell H (Fin.init t a) ⊂ weakSignCell H (Fin.init t b) :=
        fun a b hab => htc a.castSucc b.castSucc hab
      by_cases hwlast : w (Fin.last l) = 0
      · have hmass' : (∑ i, Fin.init w i) = ∑ i, v i := by
          rw [Fin.sum_univ_castSucc, hwlast, add_zero] at hmass
          exact hmass
        have heq' : weightedBelief (Fin.init w) (fun i => center (Fin.init s i)) =
            weightedBelief v (fun i => center (t i)) := by
          rw [weightedBelief_split_last, hwlast, zero_smul, add_zero] at heq
          exact heq
        have hf := ihl (j + 1) (Fin.init s) t hsinit ht hscinit htc (Fin.init w) v
          (fun i => hw i.castSucc) hv hmass' heq'
        rw [weightedBelief_split_last, hwlast, zero_smul, add_zero]
        exact hf
      · by_cases hvlast : v (Fin.last j) = 0
        · have hmass' : (∑ i, w i) = ∑ i, Fin.init v i := by
            have hsplit : (∑ i, v i) = (∑ i, Fin.init v i) + v (Fin.last j) := Fin.sum_univ_castSucc _
            rw [hsplit, hvlast, add_zero] at hmass
            exact hmass
          have heq' : weightedBelief w (fun i => center (s i)) =
              weightedBelief (Fin.init v) (fun i => center (Fin.init t i)) := by
            have hsplit := weightedBelief_split_last v (fun i => center (t i))
            rw [hsplit, hvlast, zero_smul, add_zero] at heq
            exact heq
          have hf := ihj s (Fin.init t) hs htinit hsc htcinit w (Fin.init v) hw
            (fun i => hv i.castSucc) hmass' heq'
          have hsplit := weightedBelief_split_last v (fun i => f (t i))
          rw [hsplit, hvlast, zero_smul, add_zero]
          exact hf
        · have hwpos : 0 < w (Fin.last l) := lt_of_le_of_ne (hw _) (Ne.symm hwlast)
          have hvpos : 0 < v (Fin.last j) := lt_of_le_of_ne (hv _) (Ne.symm hvlast)
          have htop : s (Fin.last l) = t (Fin.last j) := by
            funext r
            have h := congrArg (fun q => SignType.sign (dotProduct (evaluatedRow H r) q)) heq
            dsimp only at h
            rw [chain_weighted_top_sign H s _ hs hsc w hw hwpos r,
              chain_weighted_top_sign H t _ ht htc v hv hvpos r] at h
            exact h
          have hweight : w (Fin.last l) = v (Fin.last j) := le_antisymm
            (chain_last_weight_ge H center t s ht hs htc hsc v w hv hw hmass.symm htop.symm heq.symm)
            (chain_last_weight_ge H center s t hs ht hsc htc w v hw hv hmass htop heq)
          have hmass' : (∑ i, Fin.init w i) = ∑ i, Fin.init v i := by
            have hsplitw : (∑ i, w i) = (∑ i, Fin.init w i) + w (Fin.last l) := Fin.sum_univ_castSucc _
            have hsplitv : (∑ i, v i) = (∑ i, Fin.init v i) + v (Fin.last j) := Fin.sum_univ_castSucc _
            rw [hsplitw, hsplitv, hweight] at hmass
            exact add_right_cancel hmass
          have heq' : weightedBelief (Fin.init w) (fun i => center (Fin.init s i)) =
              weightedBelief (Fin.init v) (fun i => center (Fin.init t i)) := by
            rw [weightedBelief_split_last w, weightedBelief_split_last v, htop, hweight] at heq
            exact add_right_cancel heq
          have hf := ihl j (Fin.init s) (Fin.init t) hsinit htinit hscinit htcinit (Fin.init w) (Fin.init v)
            (fun i => hw i.castSucc) (fun i => hv i.castSucc) hmass' heq'
          rw [weightedBelief_split_last w, weightedBelief_split_last v, htop, hweight]
          exact congrArg (fun q => q + v (Fin.last j) • f (t (Fin.last j))) hf

#print axioms face_chain_interpolation_unique

end KM.Geometry
