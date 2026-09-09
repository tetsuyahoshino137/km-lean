import KM.CellClosurePattern

/-! A ray from a strict-cell point reaches a proper boundary point. This is
the constructive reduction needed for coverage by face-chain simplexes. -/

noncomputable section
open scoped BigOperators

namespace KM.Geometry

theorem zero_sum_nonzero_has_negative {k : ℕ} (u : Fin k → ℝ)
    (hsum : ∑ c, u c = 0) (hne : u ≠ 0) : ∃ c, u c < 0 := by
  by_contra! h
  apply hne
  funext c
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => h c)).mp hsum c (Finset.mem_univ c)

/-- Every point of a weak cell different from a chosen strict point lies on
a segment from that strict point to a point on a proper boundary sign cell.
The proof takes the maximum feasible ray parameter in a closed bounded subset
of the real line, then uses the already-proved active-direction lemma. -/
theorem weak_cell_ray_boundary {m k : ℕ} (H : PayoffMatrix m k)
    (s : RowLabel m k → SignType) {b q : Fin k → ℝ}
    (hb : b ∈ strictSignCell H s) (hq : q ∈ weakSignCell H s) (hqb : q ≠ b) :
    ∃ y ∈ weakSignCell H s, y ∉ strictSignCell H s ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ q = (1 - t) • b + t • y := by
  let u : Fin k → ℝ := q - b
  have hsum : ∑ c, u c = 0 := by
    simp [u, Finset.sum_sub_distrib, hq.1.2, hb.1.2]
  have hune : u ≠ 0 := sub_ne_zero.mpr hqb
  obtain ⟨c, hc⟩ := zero_sum_nonzero_has_negative u hsum hune
  let ray : ℝ → Fin k → ℝ := fun t => b + t • u
  let T : Set ℝ := {t | 0 ≤ t ∧ ray t ∈ weakSignCell H s}
  have hcont : Continuous ray := by fun_prop
  have hclosed : IsClosed T := isClosed_Ici.inter ((weakSignCell_closed H s).preimage hcont)
  have hone : (1 : ℝ) ∈ T := by
    refine ⟨zero_le_one, ?_⟩
    simpa [ray, u] using hq
  have hbounded : BddAbove T := by
    refine ⟨b c / (-u c), ?_⟩
    intro t ht
    have hcoord := ht.2.1.1 c
    change 0 ≤ b c + t * u c at hcoord
    apply (le_div_iff₀ (neg_pos.mpr hc)).mpr
    nlinarith
  have hmax : sSup T ∈ T := hclosed.csSup_mem ⟨1, hone⟩ hbounded
  have hmaxge : 1 ≤ sSup T := le_csSup hbounded hone
  let y := ray (sSup T)
  have hy : y ∈ weakSignCell H s := hmax.2
  have hynot : y ∉ strictSignCell H s := by
    intro hystrict
    have hactive : ∀ r, dotProduct (evaluatedRow H r) y = 0 →
        dotProduct (evaluatedRow H r) u = 0 := by
      intro r hyr
      have hs0 : s r = .zero := by simpa [hyr] using (hystrict.2 r).symm
      have hbr : dotProduct (evaluatedRow H r) b = 0 :=
        sign_eq_zero_iff.mp (by simpa only [hs0] using hb.2 r)
      have hqr : dotProduct (evaluatedRow H r) q = 0 := by
        simpa only [hs0, weakSignConstraint] using hq.2 r
      simp only [u, dotProduct_sub, hqr, hbr, sub_self]
    obtain ⟨radius, hr, hnear⟩ := Metric.eventually_nhds_iff.mp
      (active_direction_feasible_near_zero H s hy u hsum hactive)
    have hfuture : sSup T + radius / 2 ∈ T := by
      refine ⟨by linarith, ?_⟩
      have heq : ray (sSup T + radius / 2) = y + (radius / 2) • u := by
        funext j
        simp only [ray, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      apply hnear
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hcontra := le_csSup hbounded hfuture
    linarith
  have hmaxpos : 0 < sSup T := by linarith
  refine ⟨y, hy, hynot, (sSup T)⁻¹, inv_pos.mpr hmaxpos, ?_, ?_⟩
  · exact inv_le_one_of_one_le₀ hmaxge
  · funext j
    simp only [y, ray, u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hmaxne : sSup T ≠ 0 := ne_of_gt hmaxpos
    field_simp
    ring

#print axioms weak_cell_ray_boundary

end KM.Geometry
