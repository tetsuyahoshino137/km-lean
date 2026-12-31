import KM.PartB.ComparisonTargets
import KM.PartB.Expected
import KM.PartB.Rank
import KM.PartA.Induction

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
variable {H J k : ℕ}

private theorem loss_half [NeZero J] (hI : 2 ≤ Fintype.card I) (σ τ : Policy A H J)
    (s t : Word (SigB A J) k) (hk : k ≤ H) :
    loss J (moveB σ τ s t) ≤ pDist (Q σ s) (Q τ t) / 2 := by
  have h := matchingLossStatement_proved hI H J σ τ s t hk
  exact h.1.trans (h.2.1.trans h.2.2)

private theorem joint_distance [NeZero J] (σ τ : Policy A H J)
    (s t : Word (SigB A J) k) (hk : k ≤ H) :
    (∑ c, |diffB σ τ s t c|) / 2 ≤ (Fintype.card I : ℝ) * pDist (Q σ s) (Q τ t) := by
  have h := matchingDistanceStatement_proved H J σ τ s t hk
  linarith only [h]

private theorem pure_at_max {B : Type} [Fintype B] (p : DiscreteProb B) (f : B → ℝ) (a : B)
    (best : ∀ y, 0 < p y → ∀ x, f x ≤ f y) (strict : ∀ y, y ≠ a → f y < f a) :
    p a = 1 := by
  apply point_mass
  intro y hy
  exact le_antisymm (le_of_not_gt fun h => (strict y hy).not_ge (best y h a)) (p.nonneg _)

/-- Specialize the uniform average to the last signal. -/
private theorem last_average (u : Policy A H J) (s : Word (SigB A J) H) (i : I) (a : A i) :
    Q u s i a = avg fun z => u i (s,z) a := by
  have hp (t : Word (SigB A J) H) : pref t (le_refl H) = t := rfl
  rw [averageStatement_proved A H J u s le_rfl, Fintype.sum_prod_type]
  simp only [hp, Nat.sub_self, Fintype.card_prod, show Fintype.card (Word (SigB A J) 0) = 1 by
    simp [Word], one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq', avg]

/-- This is the only use of the equilibrium characterization in the comparison. -/
theorem lastSignalStatement_proved :
    LastSignalStatement (A := A) := by
  intro hI hA g hg b H J inst v σ τ hσ hτ s t hx u w p m
  letI : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hI)
  obtain ⟨bad, _, size, strict⟩ := rankingStatement_proved hI hA g hg b H J u w s t hx
  have best := bneStatement_proved g H J b hI (NeZero.pos J) v
  have hp (i : I) : tv (Q u s i) (Q w t i) ≤ loss J m + alphaB A (H+1) J := by
    let f (z : SigB A J) := u i (s,z)
    let f' (z : SigB A J) := w i (t,z)
    have hf (z) : IsProbability (f z).mass := ⟨(f z).nonneg,(f z).finite_total⟩
    have hf' (z) : IsProbability (f' z).mass := ⟨(f' z).nonneg,(f' z).finite_total⟩
    have e1 : Q u s i = fun a => avg fun z => f z a := funext fun a => last_average u s i a
    have e2 : Q w t i = fun a => avg fun z => f' z a := funext fun a => last_average w t i a
    rw [e1, e2]
    have hbad := (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (SigB A J))).mpr size
    refine (averagingBStatement_proved J m (fun z => (f z).mass) (fun z => (f' z).mass)
      hf hf').trans (add_le_add_left (le_trans ?_ hbad) _)
    apply fraction_bad (matched J m) bad (fun z => tv (f z) (f' (shift m z)))
      (fun z => tv_le_one (hf z) (hf' _))
    intro z hz hn
    obtain ⟨a,ha⟩ := strict z hz hn i
    apply same_pure_tv
    exact ⟨a, pure_at_max (f z) (fun y => G g i y (X b u (extend s z))) a
      (((best σ).mp hσ).2 i (s,z)) (fun y hy => (ha y hy).1),
      pure_at_max (f' (shift m z)) (fun y => G g i y (X b w (extend t (shift m z)))) a
      (((best τ).mp hτ).2 i (t, shift m z)) (fun y hy => (ha y hy).2)⟩
  have h1 : p ≤ loss J m + alphaB A (H+1) J := ciSup_le hp
  have h2 : p ≤ 2 * alphaB A (H+1) J := by
    have hl : loss J m ≤ p / 2 := loss_half hI u w s t le_rfl
    linarith only [h1,hl]
  refine ⟨hp,h2,?_,joint_distance u w s t le_rfl,?_⟩
  · have dec := sharedStatement_proved A H J
    rw [(dec u s le_rfl).2.2.1 rfl, (dec w t le_rfl).2.2.1 rfl]
    rfl
  · refine (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Fintype.card I)).trans ?_
    rw [errB, show H+1-H = 1 by omega, pow_one]
    exact le_of_eq (by ring)

theorem stepStatement_proved : StepStatement (A := A) := by
  intro hI b H J inst σ τ k hk ih s t hx p m e
  letI : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hI)
  have dec := sharedStatement_proved A H J
  have hloss : loss J m ≤ p / 2 := loss_half hI σ τ s t hk.le
  have he : 0 ≤ e := by unfold e errB alphaB; positivity
  have hc : tv (cont σ s) (cont τ t) ≤ loss J m + e := by
    have ha := averagingBStatement_proved J m (fun z => mu σ (extend s z)) (fun z => mu τ (extend t z))
      (fun z => (dec σ (extend s z) hk).2.2.2.2.1) (fun z => (dec τ (extend t z) hk).2.2.2.2.1)
    refine ha.trans (add_le_add_left (fraction_bound _ _ he ?_) _)
    intro z hz
    apply ih
    intro c
    rw [Nat.cast_succ, add_mul, one_mul]
    exact matchingShiftStatement_proved hI b H J σ τ s t hk.le _ hx z hz c
  obtain ⟨hs,ms⟩ := (dec σ s hk.le).2.1 hk
  obtain ⟨ht,mt⟩ := (dec τ t hk.le).2.1 hk
  have hp : p ≤ tv (cont σ s) (cont τ t) := by
    apply ciSup_le
    intro i
    rw [← ms i, ← mt i]
    exact marginal_tv_le _ _ _
  have hp' := hp.trans hc
  have hp2 : p ≤ 2 * e := by linarith only [hp',hloss]
  have hl : loss J m ≤ e := by linarith only [hp2,hloss]
  refine ⟨hc,hp,hp',add_le_add_right hloss e,hp2,hl,?_⟩
  have herr : errB A H J k = 2 * (Fintype.card I : ℝ) * e := by
    unfold e errB
    rw [show H+1-k = H+1-(k+1)+1 by omega, pow_succ]
    ring
  rw [herr]
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  exact (tv_two_terms _ _ _ _ _ _ (by positivity) (by positivity) hs ht).trans
    (mix_step hk he hn hp2 (joint_distance σ τ s t hk.le) (by linarith only [hc,hl]))

theorem comparisonStatement_proved :
    ComparisonStatement (A := A) := by
  intro hI hA g hg b H J inst v σ τ hσ hτ k hk
  refine Nat.decreasingInduction (motive := fun j _ => boundAt b (play v σ) (play v τ) j) ?_ ?_ hk
  · intro j hj ih s t hx
    exact (stepStatement_proved hI b H J _ _ hj ih s t hx).2.2.2.2.2.2
  · intro s t hx
    obtain ⟨_,_,heq,hd,hp⟩ := lastSignalStatement_proved hI hA g hg b H J v σ τ hσ hτ s t hx
    exact heq.le.trans (hd.trans hp)

end KM.PartB
