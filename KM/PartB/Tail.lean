import KM.PartB.EventTargets
import KM.PartB.Grid
import KM.PartA.ShockBounds

noncomputable section
open Classical
namespace KM.PartB
open PartA PartA.ShockBounds

variable {I : Type} {A : I → Type} {H J : ℕ}

namespace Centered

def entry (W : ℝ) (a : ActionProfile I A) (d : Option (Fin H)) (t : SeqB A H J) : ℝ :=
  match d with
  | none => grid W (t.2 a)
  | some l => grid W (t.1 l a)

def flip (A : I → Type) (H J : ℕ) (d : Option (Fin H)) :
    Equiv.Perm (SeqB A H J) :=
  Equiv.prodCongr
    (Equiv.piCongrRight fun l =>
      if some l = d then
        Equiv.piCongrRight (fun _ => Fin.revPerm)
      else Equiv.refl _)
    (if none = d then Equiv.piCongrRight (fun _ => Fin.revPerm) else Equiv.refl _)

theorem entry_flip {W : ℝ} (hrev : ∀ r : Fin J, grid W r.rev = -grid W r)
    (a : ActionProfile I A) (d : Option (Fin H)) (t : SeqB A H J) :
    entry W a d (flip A H J d t) = -entry W a d t := by
  cases d with
  | none => exact hrev (t.2 a)
  | some l =>
    change grid W (((if some l = some l then
      Equiv.piCongrRight (fun _ => Fin.revPerm) else Equiv.refl (SigB A J))
        (t.1 l)) a) = -grid W (t.1 l a)
    rw [if_pos rfl]
    exact hrev _

theorem entry_fixed (W : ℝ) (a : ActionProfile I A) (d b : Option (Fin H)) (h : b ≠ d)
    (t : SeqB A H J) :
    entry W a b (flip A H J d t) = entry W a b t := by
  cases b with
  | none =>
    change grid W (((if none = d then
      Equiv.piCongrRight (fun _ => Fin.revPerm) else Equiv.refl (SigB A J))
        t.2) a) = grid W (t.2 a)
    rw [if_neg h]
    rfl
  | some l =>
    change grid W (((if some l = d then
      Equiv.piCongrRight (fun _ => Fin.revPerm) else Equiv.refl (SigB A J))
        (t.1 l)) a) = grid W (t.1 l a)
    rw [if_neg h]
    rfl

variable [Fintype I]

theorem centered_eq (b : ℝ) (w : SeqB A H J) (c : ActionProfile I A) :
    mean b w c - b = (∑ d, entry (widthB I) c d w) / ((H : ℝ) + 1) := by
  rw [Fintype.sum_option]
  simp only [entry, mean, gridB, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem scale (N C W : ℝ) (h : 0 < N) :
    N * C * (W / 2)^2 / N^2 = C * (W^2 / (4*N)) := by
  field_simp
  ring

theorem variance [∀ i, Fintype (A i)] (b : ℝ) (H : ℕ)
    (hb : ∀ r : Fin J, |grid (widthB I) r| ≤ widthB I / 2)
    (hrev : ∀ r : Fin J, grid (widthB I) r.rev = -grid (widthB I) r)
    (c : ActionProfile I A) :
    (∑ w : SeqB A H J, (mean b w c - b) ^ 2) ≤
      (Fintype.card (SeqB A H J) : ℝ) * (widthB I ^ 2 / (4 * ((H : ℝ) + 1))) := by
  have h := reflection_moments (entry (widthB I) c) (flip A H J)
    (entry_flip hrev c) (entry_fixed (widthB I) c) (widthB I)
    (fun d t => by cases d <;> exact hb _)
  simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  simp only [centered_eq, div_pow, ← Finset.sum_div]
  refine (div_le_div_of_nonneg_right h.2 (sq_nonneg _)).trans (le_of_eq ?_)
  exact scale _ _ _ (by positivity)

end Centered

theorem tailStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) (b : ℝ) : TailStatement A H J b := by
  intro hi hb hj
  letI : NeZero J := ⟨hj.ne'⟩
  let T := ∀ i, SeqTy A H J i
  let h := (drawStatement_proved A H J).1
  let p : DiscreteProb T := ⟨_, h.1, (hasSum_fintype _).summable, by rw [tsum_fintype]; exact h.2⟩
  let B (w : T) := ∃ i, ¬typical b (w i)
  let D (d : I × ActionProfile I A) (w : T) := b < |mean b (w d.1) d.2 - b|
  have cover (w : T) (hw : B w) : ∃ d, D d w := by
    obtain ⟨i, hi⟩ := hw
    obtain ⟨c,hc⟩ := not_forall.mp hi
    refine ⟨(i,c), ?_⟩
    change b < |mean b (w i) c - b|
    by_contra! hx
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    exact hc ⟨by linarith, by linarith⟩
  obtain ⟨_,_,_,hbd,hrev,_⟩ := gridStatement_proved A (widthB I) J (by unfold widthB; positivity) hj
  have hm (i : I) (u : SeqB A H J) :
      p.eventMass {w | w i = u} = 1 / (Fintype.card (SeqB A H J) : ℝ) := by
    rw [event_sum]
    refine Eq.trans ?_ ((typesStatement_proved A H J).2.2 i u)
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : w i = u
    · simp only [he, ↓reduceIte]; rfl
    · simp only [he, ↓reduceIte]
  let C := widthB I ^ 2 / (4 * ((H : ℝ)+1))
  have hs := union_bound p B D cover (C / b ^ 2) (fun d =>
    uniform_tail p (fun w => w d.1) (hm d.1) (fun w => mean b w d.2 - b) C b hb
      (Centered.variance b H hbd hrev d.2))
  rw [event_sum, Fintype.card_prod, Nat.cast_mul] at hs
  refine le_trans (le_of_eq ?_) (hs.trans (le_of_eq ?_))
  · unfold atypicalMass
    apply Finset.sum_congr rfl
    intro w _
    change (if ∃ i, ¬typical b (w i) then _ else _) = _
    unfold B
    split_ifs <;> rfl
  unfold C dimB
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end KM.PartB
