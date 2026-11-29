import KM.V3.PriorTargets

noncomputable section
open scoped BigOperators
open Classical

namespace KM.V3.Prior.Data
open Geometry
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (D : Data I A)

abbrev LargeIndex := Σ _x : D.Large, Σ i : I,
  Fin D.N × Fin D.J × ({j : I // j ≠ i} → Fin D.J)

def largeProfile (w : D.LargeIndex) : D.Profile :=
  let x := w.1
  let i := w.2.1
  let k := w.2.2.1
  let s := w.2.2.2.1
  let r := w.2.2.2.2
  fun j => if h : j = i then D.orig j (D.originalAt x.val k s)
    else D.threshold j x i (Ne.symm h) (r ⟨j,h⟩)

private theorem original_largeProfile (w : D.LargeIndex) (j : I) :
    D.isOriginal j (D.largeProfile w j) ↔ j = w.2.1 := by
  by_cases h : j = w.2.1
  · simp only [largeProfile, h, dif_pos, isOriginal, iff_true]
    exact ⟨_, rfl⟩
  · simp [largeProfile, h, isOriginal, orig, threshold]

theorem largeSupport_profile (w : D.LargeIndex) : D.largeSupport (D.largeProfile w) := by
  rcases w with ⟨x, i, k, s, r⟩
  refine ⟨x, i, D.originalAt x.val k s, rfl, ?_, ?_⟩
  · simp [largeProfile]
  · intro j
    exact ⟨r j, by simp [largeProfile, j.property]⟩

theorem range_largeProfile : Set.range D.largeProfile = {t | D.largeSupport t} := by
  ext t
  constructor
  · rintro ⟨w,rfl⟩
    exact D.largeSupport_profile w
  · rintro ⟨x, i, o, ho, hi, hrest⟩
    choose r hr using hrest
    refine ⟨⟨x, i, o.1, o.2.2, r⟩, ?_⟩
    funext j
    by_cases h : j = i
    · subst j
      simp only [largeProfile, dif_pos rfl, hi]
      congr 1
      rcases o with ⟨k,ξ,s⟩
      change Comparison.prefix _ x.val = ξ at ho
      simp [originalAt, ho]
    · simpa [largeProfile, h] using (hr ⟨j,h⟩).symm

theorem largeProfile_injective : Function.Injective D.largeProfile := by
  rintro ⟨x,i,k,s,r⟩ ⟨x',i',k',s',r'⟩ he
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp D.hI
  have hi : i = i' := (D.original_largeProfile ⟨x',i',k',s',r'⟩ i).mp (by
    rw [← he]
    exact (D.original_largeProfile _ i).mpr rfl)
  subst i'
  have ha := congrFun he i
  simp [largeProfile, orig] at ha
  have hk : k = k' := congrArg Sigma.fst ha
  have hs : s = s' := congrArg (fun o : D.Original => o.2.2) ha
  subst k'; subst s'
  have hr (j : {j : I // j ≠ i}) : x = x' ∧ r j = r' j := by
    have hh := congrFun he j.val
    simpa [largeProfile, j.property, threshold] using hh
  obtain ⟨j,hj⟩ := exists_ne i
  rcases (hr ⟨j,hj⟩).1 with rfl
  have hrr : r = r' := funext fun j => (hr j).2
  subst r'
  rfl

def largeSupportEquiv : D.LargeIndex ≃ {t : D.Profile // D.largeSupport t} :=
  Equiv.ofBijective (fun w => ⟨D.largeProfile w, D.largeSupport_profile w⟩) (by
    constructor
    · intro w v he
      exact D.largeProfile_injective (congrArg Subtype.val he)
    · intro t
      have ht : t.val ∈ Set.range D.largeProfile := by rw [D.range_largeProfile]; exact t.property
      obtain ⟨w, hw⟩ := ht
      exact ⟨w, Subtype.ext hw⟩)

theorem sum_largeSupport (f : D.Profile → ℝ) :
    (∑ t : D.Profile, if D.largeSupport t then f t else 0) =
      ∑ w : D.LargeIndex, f (D.largeProfile w) := by
  letI : Nonempty D.Profile := ⟨fun i => D.commit i (D.designatedZero i)⟩
  rw [← Finset.sum_filter]
  have h := (D.largeSupportEquiv).sum_comp (fun t => f t.val)
  calc
    _ = ∑ t : {t : D.Profile // D.largeSupport t}, f t.val :=
      by simpa using (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := D.largeSupport) f).symm
    _ = _ := h.symm

theorem total_pi2 : (∑ t, D.pi2 t) = (Fintype.card I : ℝ) * D.ProbLarge := by
  have hi (i : I) : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq]
  unfold pi2 ProbLarge
  rw [D.sum_largeSupport (fun _ => D.fullMass / ((D.N : ℝ) * (D.J : ℝ) ^ Fintype.card I))]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hi, Nat.cast_mul, Nat.cast_pow]
  have hp : (D.J : ℝ) ^ Fintype.card I = (D.J : ℝ) ^ (Fintype.card I - 1) * D.J := by
    rw [← pow_succ]
    congr 1
    have := D.hI
    omega
  rw [hp]
  field_simp [Nat.cast_ne_zero.mpr D.N_pos.ne', Nat.cast_ne_zero.mpr D.J_pos.ne']
  change (Fintype.card D.Large : ℝ) * (Fintype.card I : ℝ) * D.fullMass = _
  ring

end KM.V3.Prior.Data
