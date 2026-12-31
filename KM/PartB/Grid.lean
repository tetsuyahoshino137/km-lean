import KM.PartB.GridTargets
import KM.PartA.Grid
import KM.PartA.Payoffs

noncomputable section
open Classical
namespace KM.PartB
open PartA

variable {I : Type} {A : I → Type}
variable {H J k : ℕ}

theorem signalStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (J : ℕ) (b : ℝ) : SignalStatement A J b := by
  intro hi hj
  have hw : 0 < widthB I := by unfold widthB; positivity
  obtain ⟨_, _, hm, hb, _, ha⟩ := gridStatement_proved A (widthB I) J hw hj
  have hd (r s : Fin J) : gridB I b r - gridB I b s =
      ((r.val : ℝ) - s.val) * mesh (widthB I) J := by
    unfold gridB grid
    ring
  refine ⟨?_, hd, ?_, ?_, ?_⟩
  · intro r s e
    have h := hd r s
    rw [e, sub_self] at h
    have he := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hm.ne')
    exact Fin.ext (Nat.cast_injective (R := ℝ) he)
  · unfold gridB avg
    unfold avg at ha
    rw [Finset.sum_add_distrib, add_div, ha]
    simp [mul_div_cancel_left₀, hj.ne']
  · intro r
    simpa only [gridB, add_sub_cancel_left] using hb r
  · simp only [SigB, Fintype.card_fun, Fintype.card_fin, dimB]

theorem drawStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) [NeZero J] :
    DrawStatement A H J :=
  experimentStatement_proved (SigB A J) H (fun _ : I => SigB A J)

theorem typesStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) [NeZero J] :
    TypesStatement A H J :=
  conditionalTypesStatement_proved (SigB A J) H (fun _ : I => SigB A J)

theorem averageStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) :
    AverageStatement A H J := by
  intro σ k s hk i a
  rw [Q, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : pref w.1 hk = s <;> simp only [fiberWeight, dif_pos hk, hw, ↓reduceIte, one_div_mul_eq_div, zero_mul, zero_div]

theorem cumulativeStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)]
    (H J : ℕ) (b : ℝ) : CumulativeStatement A H J b := by
  intro σ
  refine ⟨fun c => ?_, ?_⟩
  · simp [X]
  intro k s z c
  unfold X
  rw [Fin.sum_univ_castSucc, add_assoc]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro l _
    have hp := pref_extend_eq s z (Nat.le_of_lt l.isLt)
    have ht : extend s z l.castSucc = s l := Fin.snoc_castSucc (α := fun _ => SigB A J) z s l
    rw [ht, hp]
  · rw [pref_extend_all]
    simp [extend]

theorem x_extend [Fintype I] [∀ i, Fintype (A i)] (b : ℝ) (σ : Policy A H J) (s : Word (SigB A J) k) (z : SigB A J) (c : ActionProfile I A) :
    X b σ (extend s z) c = X b σ s c + jointLaw (Q σ s) c + gridB I b (z c) :=
  (cumulativeStatement_proved A H J b σ).2 s z c

theorem sharedStatement_proved (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] (H J : ℕ) [NeZero J] :
    SharedStatement A H J :=
  decompositionStatement_proved (SigB A J) H (fun _ : I => SigB A J) A

end KM.PartB
