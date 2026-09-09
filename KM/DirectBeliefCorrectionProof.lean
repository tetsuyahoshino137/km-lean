import KM.InterpolatedCorrection

/-! The global Direct Belief Correction map. Its finite closed regions,
Gram-coordinate formulas, coverage and compatibility are all proved below
from the concrete generic sign arrangement. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace KM.Geometry

theorem directBeliefCorrectionAt_generic {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (hG : G ∉ exceptionalSet m (n + 1)) : DirectBeliefCorrectionAt G := by
  obtain ⟨radius, hr, hgeom⟩ := generic_geometry_neighborhood hG
  let θ := commonRelativeSlope G
  have hθ : 1 ≤ θ := commonRelativeSlope_ge_one G
  refine ⟨radius, 2 * θ, hr, by positivity, ?_⟩
  intro κ hκ hκr hCκ lam hlam
  have hmass : commonRelativeSlope G * κ ≤ lam := by change θ * κ ≤ lam; nlinarith
  have hlampos : 0 < lam := by nlinarith
  let X := simplex (n + 1) × errorBall m κ
  let Q : X → Fin (n + 1) → ℝ := fun p => p.1.val
  let E : X → Fin m → ℝ := fun p => p.2.val
  let A := fun (c : FiniteChain G) (p : X) => finiteChainMatrix G c (E p)
  let W := fun (c : FiniteChain G) (p : X) => finiteChainWeights G c (Q p) (E p)
  let F := fun (c : FiniteChain G) (p : X) => finiteChainFormula G c lam (Q p) (E p)
  let S : FiniteChain G → Set X := fun c => {p | (A c p).mulVec (W c p) = Q p ∧ ∀ i, 0 ≤ W c p i}
  have hQ : Continuous Q := continuous_subtype_val.comp continuous_fst
  have hE : Continuous E := continuous_subtype_val.comp continuous_snd
  have hsmall : ∀ p : X, dist (E p) 0 < radius :=
    fun p => (errorBall_dist_le hκ.le p.2).trans_lt hκr
  have hcenter : ∀ (c : FiniteChain G) (p : X) i, cellBarycenter G (c.val.2 i) (E p) ∈
      strictSignCell (perturbTable G (E p)) (c.val.2 i) :=
    fun c p => (hgeom (E p) (hsmall p)).1 c
  have hchain : ∀ (c : FiniteChain G) (p : X) i j, i < j →
      weakSignCell (perturbTable G (E p)) (c.val.2 i) ⊂ weakSignCell (perturbTable G (E p)) (c.val.2 j) :=
    fun c p => (hgeom (E p) (hsmall p)).2.1 c
  have hbase : ∀ (c : FiniteChain G) i, cellBarycenter G (c.val.2 i) 0 ∈ strictSignCell G (c.val.2 i) := by
    intro c i
    simpa only [perturbTable_zero] using (hgeom 0 (by simpa using hr)).1 c i
  have hli : ∀ (c : FiniteChain G) (p : X), LinearIndependent ℝ (A c p).col := by
    intro c p
    exact strict_chain_points_linearIndependent (perturbTable G (E p)) c.val.2
      (fun i => cellBarycenter G (c.val.2 i) (E p)) (hcenter c p) (hchain c p)
  have hA : ∀ c : FiniteChain G, Continuous (A c) :=
    fun c => (finiteChainMatrix_continuous G c).comp hE
  have hW : ∀ c : FiniteChain G, Continuous (W c) := by
    intro c
    apply continuous_iff_continuousAt.mpr
    intro p
    exact gramCoordinates_continuousAt (A c) Q p (hA c).continuousAt hQ.continuousAt (hli c p)
  have hF : ∀ c : FiniteChain G, Continuous (F c) := by
    intro c
    apply continuous_pi
    intro a
    change Continuous (fun p : X => ∑ i, W c p i *
      correctionAtVertex (cellBarycenter G (c.val.2 i) 0) (cellBarycenter G (c.val.2 i) (E p)) lam a)
    apply continuous_finset_sum
    intro i hi
    apply ((continuous_apply i).comp (hW c)).mul
    exact (continuous_const.sub (((continuous_apply a).comp
      (cellBarycenter_continuous G (c.val.2 i))).comp hE)).div_const lam
  have hclosed : ∀ c : FiniteChain G, IsClosed (S c) := by
    intro c
    have h₁ : IsClosed {p : X | (A c p).mulVec (W c p) = Q p} :=
      isClosed_eq ((hA c).matrix_mulVec (hW c)) hQ
    have h₂ : IsClosed {p : X | ∀ i, 0 ≤ W c p i} := by
      have heq : {p : X | ∀ i, 0 ≤ W c p i} = ⋂ i, {p | 0 ≤ W c p i} := by ext p; simp
      rw [heq]
      exact isClosed_iInter (fun i => isClosed_le continuous_const ((continuous_apply i).comp (hW c)))
    exact h₁.inter h₂
  have hcover : ∀ p : X, ∃ c : FiniteChain G, p ∈ S c := by
    intro p
    obtain ⟨c, w, hw, hqrep⟩ := (hgeom (E p) (hsmall p)).2.2 (Q p) p.1.property
    have hweights : W c p = w := by
      change finiteChainWeights G c (Q p) (E p) = w
      rw [hqrep]
      exact finiteChainWeights_represent G c (E p) w (hli c p)
    refine ⟨c, ?_, ?_⟩
    · rw [hweights, finiteChainMatrix_mulVec]
      exact hqrep.symm
    · rw [hweights]
      exact hw.1
  have hweights_simplex : ∀ (c : FiniteChain G) (p : X), p ∈ S c → IsSimplexPoint (W c p) := by
    intro c p hp
    exact ⟨hp.2, finiteChainWeights_sum G c (Q p) (E p) p.1.property.2 hp.1⟩
  have hrec : ∀ (c : FiniteChain G) (p : X), p ∈ S c →
      weightedBelief (W c p) (fun i => cellBarycenter G (c.val.2 i) (E p)) = Q p := by
    intro c p hp
    exact (finiteChainMatrix_mulVec G c (E p) (W c p)).symm.trans hp.1
  have hagree : ∀ (c d : FiniteChain G) (p : X), p ∈ S c → p ∈ S d → F c p = F d p := by
    intro c d p hc hd
    apply face_chain_interpolation_unique (perturbTable G (E p))
      (fun s => cellBarycenter G s (E p))
      (fun s => correctionAtVertex (cellBarycenter G s 0) (cellBarycenter G s (E p)) lam)
      c.val.1.val d.val.1.val c.val.2 d.val.2 (hcenter c p) (hcenter d p) (hchain c p) (hchain d p)
      (W c p) (W d p) hc.2 hd.2
    · exact (hweights_simplex c p hc).2.trans (hweights_simplex d p hd).2.symm
    · exact (hrec c p hc).trans (hrec d p hd).symm
  obtain ⟨raw, hraw, hraw_eq⟩ := finite_closed_pasting S F hclosed hF hcover hagree
  have hraw_simplex : ∀ p : X, IsSimplexPoint (raw p) := by
    intro p
    obtain ⟨c, hc⟩ := hcover p
    rw [hraw_eq c p hc]
    exact weightedBelief_simplex _ _ (hweights_simplex c p hc)
      (fun i => cellBarycenter_correction_simplex hG (c.val.2 i)
        ((c.property.1 i).mono (strictSignCell_subset_weak G _)) (E p) hκ.le p.2.property hlampos hmass)
  let R : X → simplex (n + 1) := fun p => ⟨raw p, hraw_simplex p⟩
  refine ⟨R, hraw.subtype_mk _, ?_, ?_, ?_⟩
  · intro q e
    let p : X := (q, e)
    obtain ⟨c, hc⟩ := hcover p
    have h := (interpolated_correction_sign_support G (E p) c.val.2
      (fun i => cellBarycenter G (c.val.2 i) 0) (fun i => cellBarycenter G (c.val.2 i) (E p))
      (hbase c) (hcenter c p) c.property.2 (hchain c p) (W c p) (hweights_simplex c p hc) hlampos).1
    rw [hrec c p hc] at h
    change maximizers (interimPayoff G (mixture (Q p) (raw p) lam)) =
      maximizers (fun a => interimPayoff G (Q p) a + E p a)
    rw [hraw_eq c p hc]
    exact h
  · intro q e hezero
    let p : X := (q, e)
    obtain ⟨c, hc⟩ := hcover p
    apply Subtype.ext
    change raw p = Q p
    rw [hraw_eq c p hc]
    have he : E p = 0 := hezero
    change weightedBelief (W c p) (fun i => correctionAtVertex
      (cellBarycenter G (c.val.2 i) 0) (cellBarycenter G (c.val.2 i) (E p)) lam) = Q p
    have h := hrec c p hc
    rw [he] at h ⊢
    simp only [correctionAtVertex_zero _ hlampos]
    exact h
  · intro q e a hqa
    let p : X := (q, e)
    obtain ⟨c, hc⟩ := hcover p
    have h := (interpolated_correction_sign_support G (E p) c.val.2
      (fun i => cellBarycenter G (c.val.2 i) 0) (fun i => cellBarycenter G (c.val.2 i) (E p))
      (hbase c) (hcenter c p) c.property.2 (hchain c p) (W c p) (hweights_simplex c p hc) hlampos).2
    rw [hrec c p hc] at h
    change raw p a = 0
    rw [hraw_eq c p hc]
    exact h a hqa

theorem directBeliefCorrectionStatement_proved : DirectBeliefCorrectionStatement := by
  intro m k hm hk G hG
  cases k with
  | zero => omega
  | succ n => exact directBeliefCorrectionAt_generic G hG

#print axioms directBeliefCorrectionAt_generic
#print axioms directBeliefCorrectionStatement_proved

end KM.Geometry
