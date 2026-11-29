import KM.V3.GeometryTargets

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace KM.V3.Geometry

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

private theorem gapValues_finite {B : Type} [Fintype B] (v : B → ℝ) :
    Set.Finite {|v a - v c| | (a : B) (c : B) (_ : a ≠ c)} := by
  apply (Set.finite_range (fun p : B × B => |v p.1-v p.2|)).subset
  rintro _ ⟨a,c,_,rfl⟩
  exact ⟨(a,c),rfl⟩

theorem minGap_pos {B : Type} [Fintype B] (v : B → ℝ) (h2 : 2 ≤ Fintype.card B)
    (hv : Function.Injective v) : 0 < minGap v := by
  haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp h2
  obtain ⟨a,c,hac⟩ := exists_pair_ne B
  obtain ⟨z,hz,hzmin⟩ := Set.exists_min_image _ id (gapValues_finite v)
    (show Set.Nonempty {|v a - v c| | (a : B) (c : B) (_ : a ≠ c)} from
      ⟨_,a,c,hac,rfl⟩)
  have hm := (show IsLeast _ z from ⟨hz,hzmin⟩).csInf_mem
  change _ < sInf _
  obtain ⟨x,y,hxy,hval⟩ := hm
  rw [← hval]
  exact abs_pos.mpr (sub_ne_zero.mpr (hv.ne hxy))

theorem minGap_le {B : Type} [Fintype B] (v : B → ℝ) {a c : B} (hac : a ≠ c) :
    minGap v ≤ |v a-v c| :=
  csInf_le (gapValues_finite v).bddBelow ⟨a,c,hac,rfl⟩

private theorem affine_strip (u w α : ℝ) (hw : w ≠ 0) (hα : 0 ≤ α) :
    volume.real {s : ℝ | |u + s*w| ≤ 2*α} ≤ 4*α/|w| := by
  let r := 2*α / |w|
  let t := -u/w
  have hr : 0 ≤ r := div_nonneg (by positivity) (abs_nonneg _)
  have hs : {s : ℝ | |u + s*w| ≤ 2*α} ⊆ Set.Icc (t-r) (t+r) := by
    intro s h
    change |u + s*w| ≤ 2*α at h
    have hh : |s-t| ≤ r := by
      apply (le_div_iff₀ (abs_pos.mpr hw)).mpr
      rw [← abs_mul]
      convert h using 2
      dsimp [t]
      field_simp
      ring
    exact ⟨by linarith [(abs_le.mp hh).1], by linarith [(abs_le.mp hh).2]⟩
  calc
    _ ≤ volume.real (Set.Icc (t-r) (t+r)) := measureReal_mono hs (measure_Icc_lt_top (μ := volume)).ne
    _ = _ := by rw [Real.volume_real_Icc_of_le (by linarith)]; dsimp [r]; ring

omit [Fintype I] in
theorem gapStatement_proved (b : ℝ) (i : I) (v : A i → ℝ) : GapStatement b i v := by
  classical
  intro hb h2 hv y α hα
  let B := A i
  let T := (Finset.univ : Finset B).powersetCard 2
  let G (p : Finset B) : Set ℝ := {s | s ∈ Set.Icc 0 1 ∧
    ∃ a ∈ p, ∃ c ∈ p, a ≠ c ∧ |(y a+b*s*v a)-(y c+b*s*v c)| ≤ 2*α}
  have heq : gap b v y α = ⋃ p ∈ T, G p := by
    ext s
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨h01, a, c, hac, h⟩
      exact ⟨{a,c}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hac]⟩,
        h01,a,by simp,c,by simp,hac,h⟩
    · rintro ⟨p,_,h01,a,_,c,_,hac,h⟩
      exact ⟨h01,a,c,hac,h⟩
  have hmin := minGap_pos v h2 hv
  have hG (p : Finset B) (hp : p ∈ T) : volume.real (G p) ≤ 4*α/(b*minGap v) := by
    obtain ⟨a,c,hac,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    let u := y a-y c
    let w := b*(v a-v c)
    have hw : w ≠ 0 := mul_ne_zero hb.ne' (sub_ne_zero.mpr (hv.ne hac))
    have sub : G {a,c} ⊆ {s : ℝ | |u + s*w| ≤ 2*α} := by
      rintro s ⟨_,x,hx,z,hz,hxz,h⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hz
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
      all_goals try contradiction
      all_goals change |(y _ - y _) + s*(b*(v _-v _))| ≤ 2*α
      · convert h using 2; ring
      · rw [abs_sub_comm] at h
        convert h using 2; ring
    have hstripfin : volume {s : ℝ | |u + s*w| ≤ 2*α} ≠ ⊤ := by
      have hr : 0 ≤ 2*α / |w| := div_nonneg (by positivity) (abs_nonneg _)
      apply ne_top_of_le_ne_top (measure_Icc_lt_top (μ := volume) (a := -u/w - 2*α/|w|) (b := -u/w + 2*α/|w|)).ne
      apply measure_mono
      intro s hs
      change |u+s*w| ≤ 2*α at hs
      have hh : |s-(-u/w)| ≤ 2*α/|w| := by
        rw [le_div_iff₀ (abs_pos.mpr hw), ← abs_mul]
        convert hs using 2
        field_simp
        ring
      exact ⟨by linarith [(abs_le.mp hh).1], by linarith [(abs_le.mp hh).2]⟩
    calc
      _ ≤ volume.real {s : ℝ | |u + s*w| ≤ 2*α} := measureReal_mono sub hstripfin
      _ ≤ 4*α/|w| := affine_strip u w α hw hα
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (mul_pos hb hmin)
        simpa [w, abs_mul, abs_of_pos hb] using mul_le_mul_of_nonneg_left (minGap_le v hac) hb.le
  change volume.real (gap b v y α) ≤ _
  rw [heq]
  calc
    _ ≤ ∑ p ∈ T, volume.real (G p) := measureReal_biUnion_finset_le T G
    _ ≤ ∑ _p ∈ T, 4*α/(b*minGap v) := Finset.sum_le_sum hG
    _ = _ := by simp [T,B,respLip,Finset.card_powersetCard]; ring

end KM.V3.Geometry
