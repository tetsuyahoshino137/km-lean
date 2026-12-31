import KM.PartA.ElaborationTargets

/-!
# The variance calculation in `lem:a_elaboration`

Under the uniform marginal law each signal in the type can be reflected
separately. This pairs every off-diagonal term of the second moment with
its negative. The private entry is indexed by `none`.
-/

noncomputable section
open Classical

namespace KM.PartA

namespace ShockBounds

section Reflection
variable {T D : Type} [Fintype T] [Fintype D]

theorem zero_by_reflection (f : T → ℝ) (e : Equiv.Perm T)
    (h : ∀ t, f (e t) = - f t) : ∑ t, f t = 0 := by
  have he := Equiv.sum_comp e f
  simp only [h, Finset.sum_neg_distrib] at he
  linarith

/-- Unnormalized moments with each independent summand bounded by W/2. -/
theorem reflection_moments (x : D → T → ℝ) (e : D → Equiv.Perm T)
    (hneg : ∀ d t, x d (e d t) = - x d t)
    (hfix : ∀ d b, b ≠ d → ∀ t, x b (e d t) = x b t)
    (W : ℝ) (hb : ∀ d t, |x d t| ≤ W / 2) :
    (∑ t, ∑ d, x d t) = 0 ∧
    (∑ t, (∑ d, x d t) ^ 2) ≤
      (Fintype.card D : ℝ) * (Fintype.card T : ℝ) * (W / 2) ^ 2 := by
  constructor
  · rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun d _ => zero_by_reflection (x d) (e d) (hneg d))
  have row (d : D) :
      (∑ t, x d t * ∑ b, x b t) ≤ (Fintype.card T : ℝ) * (W / 2) ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single d]
    · calc
        _ ≤ ∑ _ : T, (W / 2) ^ 2 := by
          apply Finset.sum_le_sum
          intro t _
          rw [← sq]
          exact sq_le_sq' (abs_le.mp (hb d t)).1 (abs_le.mp (hb d t)).2
        _ = _ := by simp
    · intro b _ hbd
      apply zero_by_reflection (fun t => x d t * x b t) (e d)
      intro t
      rw [hneg, hfix d b hbd, neg_mul]
    · simp
  calc
    _ = ∑ d, ∑ t, x d t * ∑ b, x b t := by
      rw [Finset.sum_comm (f := fun d t => x d t * ∑ b, x b t)]
      simp only [sq, ← Finset.sum_mul]
    _ ≤ ∑ _ : D, (Fintype.card T : ℝ) * (W / 2) ^ 2 :=
      Finset.sum_le_sum (fun d _ => row d)
    _ = _ := by simp [mul_assoc]

end Reflection

variable {I : Type} {A : I → Type} {H J : ℕ} {i : I}

def entry (W : ℝ) (a : A i) (d : Option (Fin H)) (t : Ty A H J i) : ℝ :=
  match d with
  | none => grid W (t.2 a)
  | some l => grid W (t.1 l ⟨i,a⟩)

def flip (A : I → Type) (H J : ℕ) (i : I) (d : Option (Fin H)) :
    Equiv.Perm (Ty A H J i) :=
  Equiv.prodCongr
    (Equiv.piCongrRight fun l =>
      if some l = d then
        Equiv.piCongrRight (fun _ => Fin.revPerm)
      else Equiv.refl _)
    (if none = d then Equiv.piCongrRight (fun _ => Fin.revPerm) else Equiv.refl _)

theorem entry_flip {W : ℝ} (hrev : ∀ r : Fin J, grid W r.rev = -grid W r)
    (a : A i) (d : Option (Fin H)) (t : Ty A H J i) :
    entry W a d (flip A H J i d t) = -entry W a d t := by
  cases d with
  | none => exact hrev (t.2 a)
  | some l =>
    change grid W (((if some l = some l then
      Equiv.piCongrRight (fun _ => Fin.revPerm) else Equiv.refl (Sig A J))
        (t.1 l)) ⟨i,a⟩) = -grid W (t.1 l ⟨i,a⟩)
    rw [if_pos rfl]
    exact hrev _

theorem entry_fixed (W : ℝ) (a : A i) (d b : Option (Fin H)) (h : b ≠ d)
    (t : Ty A H J i) :
    entry W a b (flip A H J i d t) = entry W a b t := by
  cases b with
  | none =>
    change grid W (((if none = d then
      Equiv.piCongrRight (fun _ => Fin.revPerm) else Equiv.refl (Priv A J i))
        t.2) a) = grid W (t.2 a)
    rw [if_neg h]
    rfl
  | some l =>
    change grid W (((if some l = d then
      Equiv.piCongrRight (fun _ => Fin.revPerm) else Equiv.refl (Sig A J))
        (t.1 l)) ⟨i,a⟩) = grid W (t.1 l ⟨i,a⟩)
    rw [if_neg h]
    rfl

theorem shock_eq (W : ℝ) (a : A i) (t : Ty A H J i) :
    shock W i a t =
      (∑ d, entry W a d t) / ((H : ℝ) + 1) := by
  rw [Fintype.sum_option, add_comm (entry W a none t)]
  rfl

variable [Fintype I] [∀ i, Fintype (A i)]

private theorem scaled_variance (N C W : ℝ) (hN : 0 < N) :
    N * C * (W / 2) ^ 2 / N ^ 2 = C * (W ^ 2 / (4 * N)) := by
  field_simp
  ring

theorem shock_moments {W : ℝ} (H : ℕ)
    (hb : ∀ r : Fin J, |grid W r| ≤ W / 2)
    (hrev : ∀ r : Fin J, grid W r.rev = -grid W r)
    (a : A i) :
    (∑ t : Ty A H J i, shock W i a t) = 0 ∧
    (∑ t : Ty A H J i, (shock W i a t) ^ 2) ≤
      (Fintype.card (Ty A H J i) : ℝ) * (W ^ 2 / (4 * ((H : ℝ) + 1))) := by
  have h := reflection_moments (entry W a) (flip A H J i)
    (entry_flip hrev a) (entry_fixed W a) W
    (fun d t => by cases d <;> exact hb _)
  simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  simp only [shock_eq, div_pow, ← Finset.sum_div]
  constructor
  · rw [h.1, zero_div]
  · have hp : 0 < (H : ℝ) + 1 := by positivity
    refine (div_le_div_of_nonneg_right h.2 (sq_nonneg _)).trans ?_
    exact le_of_eq (scaled_variance _ _ _ hp)

section Probability

variable {Ω T D : Type} [Fintype Ω] [Fintype T] [Fintype D]

theorem event_sum (p : DiscreteProb Ω) (B : Ω → Prop) :
    p.eventMass {ω | B ω} = ∑ ω, if B ω then p ω else 0 := by
  unfold DiscreteProb.eventMass
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : B ω <;> simp [h]

theorem uniform_expectation (p : DiscreteProb Ω) (f : Ω → T)
    (h : ∀ t, p.eventMass {ω | f ω = t} = 1 / (Fintype.card T : ℝ))
    (y : T → ℝ) :
    (∑ ω, p ω * y (f ω)) = (∑ t, y t) / (Fintype.card T : ℝ) := by
  symm
  calc
    _ = ∑ t, p.eventMass {ω | f ω = t} * y t := by
      simp only [h, one_div_mul_eq_div, Finset.sum_div]
    _ = _ := by
      simp only [event_sum, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp

/-- Chebyshev's inequality for a zero-mean variable of a uniform marginal. -/
theorem uniform_tail [Nonempty T] (p : DiscreteProb Ω) (f : Ω → T)
    (h : ∀ t, p.eventMass {ω | f ω = t} = 1 / (Fintype.card T : ℝ))
    (x : T → ℝ) (B η : ℝ) (hη : 0 < η)
    (hsecond : (∑ t, (x t) ^ 2) ≤ (Fintype.card T : ℝ) * B) :
    p.eventMass {ω | η < |x (f ω)|} ≤ B / η ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  rw [event_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ ω, p ω * (x (f ω)) ^ 2 := by
      apply Finset.sum_le_sum
      intro ω _
      split_ifs with hω
      · apply mul_le_mul_of_nonneg_left _ (p.nonneg _)
        exact sq_le_sq.mpr ((abs_of_pos hη).le.trans hω.le)
      · rw [zero_mul]
        exact mul_nonneg (p.nonneg _) (sq_nonneg _)
    _ = _ := uniform_expectation p f h (fun t => (x t) ^ 2)
    _ ≤ B := by
      apply (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α := T)) :
        (0 : ℝ) < Fintype.card T)).mpr
      exact hsecond.trans_eq (mul_comm _ _)

/-- Finite subadditivity, also for a subset of the union. -/
theorem union_bound (p : DiscreteProb Ω) (B : Ω → Prop) (E : D → Ω → Prop)
    (h : ∀ ω, B ω → ∃ d, E d ω) (C : ℝ)
    (he : ∀ d, p.eventMass {ω | E d ω} ≤ C) :
    p.eventMass {ω | B ω} ≤ (Fintype.card D : ℝ) * C := by
  calc
    _ ≤ ∑ d, p.eventMass {ω | E d ω} := by
      simp only [event_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro ω _
      have hn (d : D) (_ : d ∈ Finset.univ) :
          0 ≤ if E d ω then p ω else 0 := by
        split_ifs <;> first | exact le_rfl | exact p.nonneg _
      split_ifs with hω
      · obtain ⟨d, hd⟩ := h ω hω
        have hc := Finset.single_le_sum hn (Finset.mem_univ d)
        rw [if_pos hd] at hc
        exact hc
      · exact Finset.sum_nonneg hn
    _ ≤ ∑ _ : D, C := Finset.sum_le_sum (fun d _ => he d)
    _ = _ := by simp

theorem complement_mass (p : DiscreteProb Ω) (B : Ω → Prop) :
    p.eventMass {ω | B ω} + p.eventMass {ω | ¬ B ω} = 1 := by
  rw [event_sum, event_sum, ← Finset.sum_add_distrib, ← p.finite_total]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : B ω <;> simp [h]

end Probability

end ShockBounds

end KM.PartA
