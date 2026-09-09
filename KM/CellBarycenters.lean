import KM.CandidateBounds

/-! Affinely moving averages of the distinct actual vertices of each baseline
weak cell. No triangulation is assumed or claimed in this file. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace KM.Geometry

abbrev CellVertex {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) :=
  {q : Fin (n + 1) → ℝ // q ∈ (weakSignCell G s).extremePoints ℝ}

instance {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) : Finite (CellVertex G s) :=
  (weakSignCell_extremePoints_finite G s).to_subtype

noncomputable instance {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) : Fintype (CellVertex G s) := Fintype.ofFinite _

def cellVertexCandidate {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) (v : CellVertex G s) : NonsingularCandidate G :=
  (extreme_eq_candidate G s v.property).choose

theorem cellVertexCandidate_base {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) (v : CellVertex G s) :
    v.val = affineCandidate G (cellVertexCandidate G s v).val 0 :=
  (extreme_eq_candidate G s v.property).choose_spec

def cellVertexPosition {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) (v : CellVertex G s) (e : Fin m → ℝ) : Fin (n + 1) → ℝ :=
  affineCandidate G (cellVertexCandidate G s v).val e

@[simp] theorem cellVertexPosition_base {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) (v : CellVertex G s) :
    cellVertexPosition G s v 0 = v.val := (cellVertexCandidate_base G s v).symm

def cellBarycenter {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) (e : Fin m → ℝ) : Fin (n + 1) → ℝ :=
  (Fintype.card (CellVertex G s) : ℝ)⁻¹ • ∑ v : CellVertex G s, cellVertexPosition G s v e

theorem cellBarycenter_continuous {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) : Continuous (cellBarycenter G s) := by
  apply Continuous.const_smul
  apply continuous_finset_sum
  intro v hv
  exact affineCandidate_continuous G (cellVertexCandidate G s v).val

theorem cellBarycenter_sum {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) (hn : (weakSignCell G s).Nonempty)
    (e : Fin m → ℝ) : ∑ c, cellBarycenter G s e c = 1 := by
  obtain ⟨v, hv⟩ := (weakSignCell_compact G s).extremePoints_nonempty hn
  letI : Nonempty (CellVertex G s) := ⟨⟨v, hv⟩⟩
  have hcard : (Fintype.card (CellVertex G s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  simp only [cellBarycenter, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [cellVertexPosition, affineCandidate_sum G _ e (cellVertexCandidate G s _).property,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hcard

/-- In one common neighborhood these distinct baseline vertex labels give
exactly all actual vertices, with no repetitions, of every moving weak cell. -/
theorem all_cell_vertex_positions_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ s : RowLabel m (n + 1) → SignType,
        Function.Injective (fun v : CellVertex G s => cellVertexPosition G s v e) ∧
        Set.range (fun v : CellVertex G s => cellVertexPosition G s v e) =
          (weakSignCell (perturbTable G e) s).extremePoints ℝ := by
  obtain ⟨ri, hri, hi⟩ := all_candidate_cell_incidence_radius hG
  obtain ⟨rc, hrc, hc⟩ := all_candidate_coincidences_radius hG
  refine ⟨min ri rc, lt_min hri hrc, ?_⟩
  intro e hed s
  have hei : dist e 0 < ri := lt_of_lt_of_le hed (min_le_left _ _)
  have hec : dist e 0 < rc := lt_of_lt_of_le hed (min_le_right _ _)
  constructor
  · intro v w hvw
    apply Subtype.ext
    have h := (hc e hec (cellVertexCandidate G s v) (cellVertexCandidate G s w)).mp hvw
    simpa only [← cellVertexCandidate_base] using h
  · ext q
    constructor
    · rintro ⟨v, rfl⟩
      apply feasible_candidate_extreme G (cellVertexCandidate G s v) e s
      apply (hi e hei (cellVertexCandidate G s v) s).mpr
      simpa only [← cellVertexCandidate_base] using v.property.1
    · intro hq
      obtain ⟨B, rfl⟩ := extreme_eq_base_candidate G e s hq
      have hb := (hi e hei B s).mp hq.1
      have hbext : affineCandidate G B.val 0 ∈ (weakSignCell G s).extremePoints ℝ := by
        simpa only [perturbTable_zero] using feasible_candidate_extreme G B 0 s
          (by simpa only [perturbTable_zero] using hb)
      let v : CellVertex G s := ⟨affineCandidate G B.val 0, hbext⟩
      refine ⟨v, ?_⟩
      apply (hc e hec (cellVertexCandidate G s v) B).mpr
      exact (cellVertexCandidate_base G s v).symm

theorem all_cell_barycenters_membership_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ s : RowLabel m (n + 1) → SignType, (weakSignCell G s).Nonempty →
        cellBarycenter G s e ∈ weakSignCell (perturbTable G e) s := by
  obtain ⟨radius, hr, he⟩ := all_cell_vertex_positions_radius hG
  refine ⟨radius, hr, ?_⟩
  intro e hed s hn
  obtain ⟨v, hv⟩ := (weakSignCell_compact G s).extremePoints_nonempty hn
  letI : Nonempty (CellVertex G s) := ⟨⟨v, hv⟩⟩
  have hpos : (0 : ℝ) < ∑ _v : CellVertex G s, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have h := (weakSignCell_convex (perturbTable G e) s).centerMass_mem
    (t := Finset.univ) (w := fun _v : CellVertex G s => (1 : ℝ))
    (z := fun v => cellVertexPosition G s v e) (fun _ _ => zero_le_one) hpos
    (fun v _ => ((he e hed s).2 ▸ Set.mem_range_self v).1)
  simpa [Finset.centerMass, cellBarycenter] using h

theorem cellBarycenter_forward_relative {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) (s : RowLabel m (n + 1) → SignType)
    (e : Fin m → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (he : ∀ a, |e a| ≤ κ)
    (c : Fin (n + 1)) :
    cellBarycenter G s e c ≤ (1 + commonRelativeSlope G * κ) * cellBarycenter G s 0 c := by
  have hv : ∀ v : CellVertex G s, cellVertexPosition G s v e c ≤
      (1 + commonRelativeSlope G * κ) * cellVertexPosition G s v 0 c := by
    intro v
    let B : SimplexCandidate G := ⟨cellVertexCandidate G s v,
      by simpa only [← cellVertexCandidate_base] using v.property.1.1⟩
    have h := affineCandidate_relative_abs_bound hG B e c hκ he
    have hl := le_abs_self (cellVertexPosition G s v e c - cellVertexPosition G s v 0 c)
    dsimp [B, cellVertexPosition] at *
    linarith
  simp only [cellBarycenter, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hv v)
  have hmul := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (CellVertex G s)) :
      (0 : ℝ) ≤ (Fintype.card (CellVertex G s) : ℝ)))
  simpa only [← Finset.mul_sum, mul_left_comm] using hmul

theorem cellBarycenter_base_simplex {m n : ℕ} (G : PayoffMatrix m (n + 1))
    (s : RowLabel m (n + 1) → SignType) (hn : (weakSignCell G s).Nonempty) :
    IsSimplexPoint (cellBarycenter G s 0) := by
  refine ⟨?_, cellBarycenter_sum G s hn 0⟩
  intro c
  simp only [cellBarycenter, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_nonneg (fun v _ => by simpa only [cellVertexPosition_base] using v.property.1.1.1 c)

/-- The manuscript's prescribed correction at every face average is a
probability distribution, with its needed bound supplied by the proved
common constant rather than an assumed geometric estimate. -/
theorem cellBarycenter_correction_simplex {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) (s : RowLabel m (n + 1) → SignType)
    (hn : (weakSignCell G s).Nonempty) (e : Fin m → ℝ) {κ lam : ℝ}
    (hκ : 0 ≤ κ) (he : ∀ a, |e a| ≤ κ) (hlam : 0 < lam)
    (hmass : commonRelativeSlope G * κ ≤ lam) :
    IsSimplexPoint (correctionAtVertex (cellBarycenter G s 0) (cellBarycenter G s e) lam) := by
  refine ⟨correctionAtVertex_nonneg _ _ hlam ?_,
    correctionAtVertex_sum _ _ (cellBarycenter_sum G s hn 0) (cellBarycenter_sum G s hn e) hlam⟩
  exact correctionAtVertex_bound_from_relative _ _ (cellBarycenter_base_simplex G s hn)
    (cellBarycenter_forward_relative hG s e hκ he) hmass

theorem average_sign_of_witness {ι : Type*} [Fintype ι] [Nonempty ι]
    (s : SignType) (x : ι → ℝ) (hw : ∀ i, weakSignConstraint s (x i))
    (hs : ∃ i, SignType.sign (x i) = s) :
    SignType.sign ((Fintype.card ι : ℝ)⁻¹ * ∑ i, x i) = s := by
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨i, hi⟩ := hs
  cases s with
  | neg =>
    have hsum : (∑ j, x j) < 0 :=
      (Finset.sum_neg_iff_of_nonpos (fun j _ => hw j)).mpr
        ⟨i, Finset.mem_univ i, sign_eq_neg_one_iff.mp hi⟩
    exact sign_neg (mul_neg_of_pos_of_neg hc hsum)
  | zero =>
    have hsum : (∑ j, x j) = 0 := Finset.sum_eq_zero (fun j _ => hw j)
    simp [hsum]
  | pos =>
    have hsum : 0 < ∑ j, x j :=
      (Finset.sum_pos_iff_of_nonneg (fun j _ => hw j)).mpr
        ⟨i, Finset.mem_univ i, sign_eq_one_iff.mp hi⟩
    exact sign_pos (mul_pos hc hsum)

/-- Face averages satisfy the precise strict sign pattern throughout the
common neighborhood, because every required strict inequality has an actual
vertex witness. This is the sign-cell form of the relative-interior claim. -/
theorem all_cell_barycenters_strict_radius {m n : ℕ} {G : PayoffMatrix m (n + 1)}
    (hG : G ∉ exceptionalSet m (n + 1)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ e : Fin m → ℝ, dist e 0 < radius →
      ∀ s : RowLabel m (n + 1) → SignType, (strictSignCell G s).Nonempty →
        cellBarycenter G s e ∈ strictSignCell (perturbTable G e) s := by
  obtain ⟨rv, hrv, hv⟩ := all_cell_vertex_positions_radius hG
  obtain ⟨rs, hrs, hs⟩ := all_strict_cell_nonemptiness_radius hG
  obtain ⟨rm, hrm, hm⟩ := all_cell_barycenters_membership_radius hG
  refine ⟨min rv (min rs rm), lt_min hrv (lt_min hrs hrm), ?_⟩
  intro e hed s hn
  have hev : dist e 0 < rv := lt_of_lt_of_le hed (min_le_left _ _)
  have hes : dist e 0 < rs := lt_of_lt_of_le hed
    ((min_le_right _ _).trans (min_le_left _ _))
  have hem : dist e 0 < rm := lt_of_lt_of_le hed
    ((min_le_right _ _).trans (min_le_right _ _))
  have hnw : (weakSignCell G s).Nonempty := hn.mono (strictSignCell_subset_weak G s)
  obtain ⟨v₀, hv₀⟩ := (weakSignCell_compact G s).extremePoints_nonempty hnw
  letI : Nonempty (CellVertex G s) := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨(hm e hem s hnw).1, ?_⟩
  intro r
  simp only [cellBarycenter, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  apply average_sign_of_witness
  · intro v
    have hx : cellVertexPosition G s v e ∈ (weakSignCell (perturbTable G e) s).extremePoints ℝ :=
      (hv e hev s).2 ▸ Set.mem_range_self v
    exact hx.1.2 r
  · obtain ⟨q, hq⟩ := (hs e hes s).mpr hn
    obtain ⟨w, hw, hwsign⟩ := strict_sign_witness_extreme (perturbTable G e) s
      (strictSignCell_subset_weak (perturbTable G e) s hq) r (hq.2 r)
    rw [← (hv e hev s).2] at hw
    obtain ⟨v, rfl⟩ := hw
    exact ⟨v, hwsign⟩

#print axioms all_cell_vertex_positions_radius
#print axioms cellBarycenter_correction_simplex
#print axioms all_cell_barycenters_strict_radius

end KM.Geometry
