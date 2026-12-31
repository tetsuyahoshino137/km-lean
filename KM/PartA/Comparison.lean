import KM.PartA.ComparisonTools
import KM.PartA.Matching
import KM.PartA.Decomposition

noncomputable section
open Classical
namespace KM.PartA

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- The general matching estimate, specialized using the actual recursion. -/
theorem wordMatchingStatement_proved : WordMatchingStatement (A := A) := by
  intro hI hA g H J inst v E σ τ k s t hk
  have dec := decompositionStatement_proved (Sig A J) H (Priv A J) A
  obtain ⟨hd,ht,hs,hl⟩ := matchingStatement_proved E g J hI hA (Q σ s) (Q τ t)
    (dec σ s hk).2.2.2.1 (dec τ t hk).2.2.2.1
  refine ⟨hd, ht, ?_, hl⟩
  intro r hr z hz d
  have hc := cumulativeStatement_proved g (width g) H J (NeZero.pos _) v
  rw [(hc σ).2.1 s hk, (hc τ).2.1 t hk]
  exact hs _ _ r hr z hz d

theorem matched_close {g : BaseGame I A} {H J k : ℕ} [NeZero J]
    (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (v : ValidData g (width g) H J) (σ τ : (gameA g (width g) H J v).Strategy)
    (s t : Word (Sig A J) k) (hk : k ≤ H) (hx : closeX v σ τ s t)
    (z : Sig A J) (hz : z ∈ matched J (translation v σ τ s t)) :
    closeX v σ τ (extend s z) (extend t (shift (translation v σ τ s t) z)) := by
  intro d
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact (wordMatchingStatement_proved hI hA g H J v σ τ s t hk).2.2.1 _ hx z hz d

theorem sameActionStatement_proved : SameActionStatement (A := A) := by
  intro hI hA g H J inst v E σ τ hσ hτ s t hx m z hz i hgap
  have hclose := matched_close hI hA v σ τ s t le_rfl hx z hz
  have hb := bneStatement_proved g (width g) H J (NeZero.pos _) v
  rw [mul_assoc] at hgap
  exact gap_support _ _ (fun b => X v σ (extend s z) ⟨i,b⟩)
    (fun b => X v τ (extend t (shift m z)) ⟨i,b⟩) _ hgap
    (fun b => hclose ⟨i,b⟩) ((hb σ).mp hσ i _) ((hb τ).mp hτ i _)

/-- Outside the exceptional set, each individual matched TV term is zero. -/
theorem last_marginal {g : BaseGame I A} {H J : ℕ} [NeZero J]
    (hI : 2 ≤ Fintype.card I) (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (v : ValidData g (width g) H J) (σ τ : (gameA g (width g) H J v).Strategy)
    (hσ : (gameA g (width g) H J v).IsBNE σ) (hτ : (gameA g (width g) H J v).IsBNE τ)
    (s t : Word (Sig A J) H) (hx : closeX v σ τ s t) (i : I) :
    tv (Q σ s i) (Q τ t i) ≤ loss J (translation v σ τ s t) + alpha A (H+1) J := by
  let m := translation v σ τ s t
  let f (z : Sig A J) := σ i (observed (extend s z) i)
  let f' (z : Sig A J) := τ i (observed (extend t z) i)
  let x := fun d => X v σ s d + F (gameA g (width g) H J v) g (Q σ s) d
  let bad := nearTies (width g) (H+1) J x
  have hbad := nearTieStatement_proved (width g) (H+1) J (widthStatement_proved g hI hA).1 hA x
  have hp (z) : IsProbability (f z).mass := ⟨(f z).nonneg, (f z).finite_total⟩
  have hp' (z) : IsProbability (f' z).mass := ⟨(f' z).nonneg, (f' z).finite_total⟩
  rw [final_avg σ s i, final_avg τ t i]
  refine (averaging_sig J m (fun z => (f z).mass) (fun z => (f' z).mass) hp hp').trans
    (add_le_add_left (le_trans ?_ hbad) _)
  apply fraction_bad (matched J m) bad (fun z => tv (f z) (f' (shift m z)))
    (fun z => tv_le_one (hp z) (hp' _))
  intro z hz hn
  apply same_pure_tv
  apply sameActionStatement_proved hI hA g H J v σ τ hσ hτ s t hx z hz i
  by_contra hgap
  apply hn
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ z,i,?_⟩
  have hrec := (cumulativeStatement_proved g (width g) H J (NeZero.pos _) v σ).2.1 s le_rfl z
  simp only [hrec] at hgap
  exact hgap

theorem lastWordStatement_proved : LastWordStatement (A := A) := by
  intro hI hA g H J inst v E σ τ hσ hτ s t hx p m
  letI : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hI)
  have hm := wordMatchingStatement_proved hI hA g H J v σ τ s t le_rfl
  have hloss : loss J m ≤ p / 2 := hm.2.2.2
  have h1 : p ≤ loss J m + alpha A (H+1) J :=
    ciSup_le (last_marginal hI hA v σ τ hσ hτ s t hx)
  have h2 : p ≤ 2 * alpha A (H+1) J := by linarith only [h1, hloss]
  refine ⟨h1,h2,?_⟩
  have dec := decompositionStatement_proved (Sig A J) H (Priv A J) A
  rw [(dec σ s le_rfl).2.2.1 rfl, (dec τ t le_rfl).2.2.1 rfl]
  refine hm.2.1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
  rw [errA, show H+1-H = 1 by omega, pow_one]
  exact le_of_eq (by ring)

end KM.PartA
