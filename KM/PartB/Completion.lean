import KM.PartB.ComparisonTargets
import KM.PartB.EventTargets
import KM.V3.CorollaryTargets
import KM.FiniteBNE

/-! Parameter choices in app:b_completion and both forms of cor:main_b. -/
noncomputable section
open Classical
namespace KM.PartB

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]

/-- With N = H + 1 fixed, the strict threshold for J in app:b_completion
gives the desired strict bound for e₀. -/
private lemma first_error {H J : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hJ : 0 < J)
    (hfine : 2 * (2 * (Fintype.card I : ℝ)) ^ (H+1) * pairCount A *
      (2 * (dimB A : ℝ) * ((H+1 : ℕ) : ℝ) + 1) / ρ < J) :
    errB A H J 0 < ρ / 2 := by
  rw [errB, Nat.sub_zero, alphaB, ← mul_div_assoc,
    div_lt_div_iff₀ (Nat.cast_pos.mpr hJ) (by norm_num : (0 : ℝ) < 2)]
  linarith only [(div_lt_iff₀ hρ).mp hfine]

/-- B25. Choose b, then N, then J before constructing the single elaboration.
All bounds on its diameter are uniform over the two equilibria. -/
theorem main_of_bounds
    (hconstruct : ∀ (g : BaseGame I A) (H J : ℕ) (b : ℝ), ConstructionStatement g H J b)
    (hfin : ∀ (g : BaseGame I A) (H J : ℕ) (b : ℝ), FiniteStatement g H J b)
    (homega : ∀ (H J : ℕ) (b : ℝ), OmegaStatement A H J b)
    (helab : ∀ (g : BaseGame I A) (H J : ℕ) (b : ℝ), ElaborationStatement g H J b)
    (hout : OutcomeBoundStatement (A := A)) : V3.MainTheoremStatement (A := A) := by
  intro hI hA g hg ε hε ρ hρ
  haveI : ∀ i, Nonempty (A i) := fun i =>
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) (hA i))
  have hn : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < (dimB A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨b, hb, hb'⟩ := exists_between
    (show 0 < min (ε / (3 * (Fintype.card I : ℝ) * dimB A))
      (ρ / (4 * (Fintype.card I : ℝ) * dimB A)) from lt_min (by positivity) (by positivity))
  obtain ⟨hbε, hbρ⟩ := lt_min_iff.mp hb'
  obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (widthB I ^ 2 / (4 * b ^ 3)))
  have hN₂ : 2 ≤ N := by exact_mod_cast (max_le_iff.mp hN).1
  let H := N - 1
  have hlength : H + 1 = N := Nat.sub_add_cancel (by omega)
  have hlarge : widthB I ^ 2 / (4 * b ^ 3) ≤ (H : ℝ) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, hlength]
    exact (max_le_iff.mp hN).2
  obtain ⟨J, hfine⟩ := exists_nat_gt
    (2 * (2 * (Fintype.card I : ℝ)) ^ (H+1) * pairCount A *
      (2 * (dimB A : ℝ) * ((H+1 : ℕ) : ℝ) + 1) / ρ)
  have hJ : 0 < J := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hfine)
  letI : NeZero J := ⟨hJ.ne'⟩
  let v := hconstruct g H J b hJ
  let E := gameB v
  have hfinite : E.IsFinite := hfin g H J b v
  have he : E.IsEpsilonElaboration g ε := by
    apply (helab g H J b hI hb hJ hlarge v).2.2
    linarith only [(lt_div_iff₀ (by positivity)).mp hbε]
  have hΩ : bigOmega A H J b < ρ / 2 := by
    apply (homega H J b hb hJ).2.2.trans_lt
    linarith only [(lt_div_iff₀ (by positivity)).mp hbρ]
  have hbound : errB A H J 0 + bigOmega A H J b < ρ :=
    (add_lt_add (first_error hρ hJ hfine) hΩ).trans_eq (add_halves ρ)
  have hex := E.bne_exists_of_paper_actions hfinite hA
  refine ⟨E, hfinite, he, hex, lt_of_le_of_lt ?_ hbound⟩
  apply csSup_le (E.outcomeDistances_nonempty hex)
  rintro _ ⟨σ, τ, hσ, hτ, rfl⟩
  exact hout hI hA g hg b H J v σ τ hσ hτ

/-- B26. The contradiction in cor:main_b only requires the elaboration from
thm:main_b, which has a finite type space. Use tolerance ρ/2 on each side of the triangle. -/
theorem finite_of_main (hm : V3.MainTheoremStatement (A := A)) :
    V3.FiniteRobustDistributionUniqueStatement (A := A) := by
  intro hI hA g hg μ ν hμ hν
  by_contra hne
  have ht : 0 < tv μ ν := by
    by_contra! htv
    apply hne
    funext a
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((coordinate_abs_sub_le_tv hμ.1 hν.1 a).trans htv))
  let ρ := tv μ ν / 2
  have hρ : 0 < ρ := half_pos ht
  obtain ⟨ε₁, hε₁, r₁⟩ := hμ.2 (ρ / 2) (half_pos hρ)
  obtain ⟨ε₂, hε₂, r₂⟩ := hν.2 (ρ / 2) (half_pos hρ)
  have hε := lt_min hε₁ hε₂
  obtain ⟨E, hfin, he, _, hd⟩ := hm hI hA g hg _ hε ρ hρ
  obtain ⟨σ, hσ, hσμ⟩ := r₁ _ hε (min_le_left _ _) E hfin he
  obtain ⟨τ, hτ, hτν⟩ := r₂ _ hε (min_le_right _ _) E hfin he
  have hστ := (E.tv_le_outcomeDiameter hσ hτ).trans_lt hd
  rw [tv_symm] at hσμ
  have hlt : tv μ ν < tv μ ν := calc
    tv μ ν ≤ tv μ (E.outcomeMass σ) + tv (E.outcomeMass σ) ν := tv_triangle _ _ _
    _ ≤ tv μ (E.outcomeMass σ) +
        (tv (E.outcomeMass σ) (E.outcomeMass τ) + tv (E.outcomeMass τ) ν) :=
      add_le_add le_rfl (tv_triangle _ _ _)
    _ < ρ / 2 + (ρ + ρ / 2) := add_lt_add_of_le_of_lt hσμ (add_lt_add_of_lt_of_le hστ hτν)
    _ = tv μ ν := by unfold ρ; ring
  exact lt_irrefl _ hlt

private lemma restrict_to_finite {g : BaseGame I A} {μ : ActionProfile I A → ℝ}
    (h : V3.RobustDistribution g μ) : V3.FiniteRobustDistribution g μ := by
  refine ⟨h.1, ?_⟩
  intro δ hδ
  obtain ⟨ε, hε, hr⟩ := h.2 δ hδ
  exact ⟨ε, hε, fun e he h₁ E _ => hr e he h₁ E⟩

theorem robust_of_main (hm : V3.MainTheoremStatement (A := A)) :
    V3.RobustDistributionUniqueStatement (A := A) := by
  intro hI hA g hg μ ν hμ hν
  exact finite_of_main hm hI hA g hg μ ν (restrict_to_finite hμ) (restrict_to_finite hν)

end KM.PartB
