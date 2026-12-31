import KM.PartA.Beliefs
import KM.PartA.ComparisonTargets

noncomputable section
open Classical
namespace KM.PartA

variable {I : Type} {A : I → Type} {H J : ℕ} {B : Type} [Fintype B]

theorem point_mass (p : DiscreteProb B) (a : B) (h : ∀ b, b ≠ a → p b = 0) : p a = 1 := by
  rw [← p.finite_total]
  exact (Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun b _ => h b)).symm

theorem exclusive (p : DiscreteProb B) (a : B) (hp : p a = 1) (b : B) (hb : b ≠ a) :
    p b = 0 := by
  have ht := two_coordinates_le_one (p := p.mass) ⟨p.nonneg, p.finite_total⟩ hb
  have hn := p.nonneg b
  linarith

theorem same_pure_tv (p q : DiscreteProb B) (h : ∃ b, p b = 1 ∧ q b = 1) :
    tv p q = 0 := by
  obtain ⟨a,hp,hq⟩ := h
  have he : p.mass = q.mass := by
    funext b
    by_cases hb : b = a
    · rw [hb, hp, hq]
    · rw [exclusive p a hp b hb, exclusive q a hq b hb]
  rw [he, tv_self]

/-- Stability of a strict maximizer with gap greater than twice the error. -/
theorem gap_support (p q : DiscreteProb B) (x y : B → ℝ) (r : ℝ)
    (hgap : HasGap x (2*r)) (hxy : ∀ a, |x a - y a| ≤ r)
    (hp : ∀ a, 0 < p a → ∀ b, x b ≤ x a)
    (hq : ∀ a, 0 < q a → ∀ b, y b ≤ y a) :
    ∃ a, p a = 1 ∧ q a = 1 := by
  obtain ⟨a,ha⟩ := hgap
  refine ⟨a, point_mass p a ?_, point_mass q a ?_⟩
  · intro b hb
    by_contra hn
    linarith [ha b hb, hp b (lt_of_le_of_ne (p.nonneg b) (Ne.symm hn)) a,
      (abs_nonneg _).trans (hxy a)]
  · intro b hb
    by_contra hn
    linarith [ha b hb, hq b (lt_of_le_of_ne (q.nonneg b) (Ne.symm hn)) a,
      (abs_le.mp (hxy a)).2, (abs_le.mp (hxy b)).1]

theorem tv_two_terms (p q u v p' q' : B → ℝ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : ∀ a, p a = c * u a + d * p' a) (hq : ∀ a, q a = c * v a + d * q' a) :
    tv p q ≤ c * tv u v + d * tv p' q' := by
  have h (a : B) : |p a - q a| ≤ c * |u a - v a| + d * |p' a - q' a| := by
    rw [hp, hq, add_sub_add_comm, ← mul_sub, ← mul_sub]
    simpa only [abs_mul, abs_of_nonneg hc, abs_of_nonneg hd] using
      abs_add_le (c * (u a - v a)) (d * (p' a - q' a))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  unfold tv
  linarith

theorem fraction_bound {D : Type} [Fintype D] (S : Finset D) (f : D → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ z ∈ S, f z ≤ r) :
    (∑ z ∈ S, f z) / (Fintype.card D : ℝ) ≤ r := by
  rcases isEmpty_or_nonempty D with he | hn
  · simpa [Fintype.card_eq_zero] using hr
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card D)]
  calc
    _ ≤ ∑ _z ∈ S, r := Finset.sum_le_sum h
    _ = r * S.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast S.card_le_univ) hr

theorem fraction_bad {D : Type} [Fintype D] (S T : Finset D) (f : D → ℝ)
    (h1 : ∀ z, f z ≤ 1) (h0 : ∀ z ∈ S, z ∉ T → f z = 0) :
    (∑ z ∈ S, f z) / (Fintype.card D : ℝ) ≤ (T.card : ℝ) / (Fintype.card D : ℝ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ z ∈ S, if z ∈ T then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      split
      · exact h1 z
      · rename_i he
        exact le_of_eq (h0 z hz he)
    _ = ((S.filter (· ∈ T)).card : ℝ) := by rw [← Finset.sum_filter]; simp
    _ ≤ _ := by exact_mod_cast Finset.card_le_card
                  (show S.filter (· ∈ T) ⊆ T from fun _ hh => (Finset.mem_filter.mp hh).2)

variable [Fintype I] [∀ i, Fintype (A i)]

theorem marginal_tv_le (p q : ActionProfile I A → ℝ) (i : I) :
    tv (marg p i) (marg q i) ≤ tv p q := by
  let f := fun (a : A i) (b : ActionProfile I A) => if b i = a then p b - q b else 0
  have h (a : A i) : marg p i a - marg q i a = ∑ b, f a b := by
    unfold marg
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases he : b i = a <;> simp [f, he]
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ a, ∑ b, |f a b| := Finset.sum_le_sum fun a _ => by
      rw [h]; exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single_of_mem (b i) (Finset.mem_univ _)]
      · simp [f]
      · intro c _ hc
        simp [f, Ne.symm hc]

theorem project_avg [NeZero J] (i : I) (f : Priv A J i → ℝ) :
    avg (fun z : Sig A J => f (fun b => z ⟨i,b⟩)) = avg f := by
  let D := ∀ j : {j : I // j ≠ i}, Priv A J j
  let e : Sig A J ≃ Priv A J i × D :=
    (Equiv.piCurry (fun j (_ : A j) => Fin J)).trans (Equiv.piSplitAt i (Priv A J))
  have h : Fintype.card (Sig A J) = Fintype.card (Priv A J i) * Fintype.card D :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hd : (Fintype.card D : ℝ) ≠ 0 := by unfold D Priv; positivity
  unfold avg
  change (∑ z, (fun x : Priv A J i × D => f x.1) (e z)) / _ = _
  rw [e.sum_comp (fun x => f x.1), h, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  field_simp

theorem final_avg [NeZero J] (σ : ∀ i, Ty A H J i → DiscreteProb (A i))
    (s : Word (Sig A J) H) (i : I) :
    Q σ s i = fun b => avg fun z => σ i (observed (extend s z) i) b := by
  funext b
  simp only [observed_extend, Q_last]
  exact (project_avg i (fun v => σ i (s,v) b)).symm

end KM.PartA
