import KM.PartA.ExperimentTargets

/-!
# Types, common prior and payoffs in Section `sec:a_elaboration`

The length parameter is H = N - 1. The last observation contains only the
player's own components. In particular L is absent from the type space.
-/

noncomputable section

namespace KM.PartA

open Classical

variable {I : Type} {A : I → Type}

abbrev Ty (A : I → Type) (H J : ℕ) := Obs (Sig A J) H (Priv A J)

/-- `eq:a_shock`. -/
def shock (W : ℝ) {H J : ℕ} (i : I) (a : A i) (t : Ty A H J i) : ℝ :=
  ((∑ l, grid W (t.1 l ⟨i, a⟩)) + grid W (t.2 a)) / ((H : ℝ) + 1)

/-- `eq:a_payoff`. -/
def perturbed (g : BaseGame I A) (W : ℝ) (H J : ℕ) (i : I)
    (a : ActionProfile I A) (t : ∀ j, Ty A H J j) : ℝ :=
  g i a + shock W i (a i) (t i)

variable [Fintype I] [∀ i, Fintype (A i)]

/-- Proof fields needed to package the explicit prior and payoffs. -/
structure ValidData (g : BaseGame I A) (W : ℝ) (H J : ℕ) : Prop where
  nonneg : ∀ t, 0 ≤ rawPrior (Sig A J) H (Priv A J) t
  summable : Summable (rawPrior (Sig A J) H (Priv A J))
  total : ∑' t, rawPrior (Sig A J) H (Priv A J) t = 1
  positive : ∀ i ti, 0 < typeMarginal I
    ⟨rawPrior (Sig A J) H (Priv A J), nonneg, summable, total⟩ i ti
  uniform : ∀ i ti, typeMarginal I
    ⟨rawPrior (Sig A J) H (Priv A J), nonneg, summable, total⟩ i ti =
      1 / (Fintype.card (Ty A H J i) : ℝ)
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ i a t, |perturbed g W H J i a t| ≤ M

def gameA (g : BaseGame I A) (W : ℝ) (H J : ℕ) (v : ValidData g W H J) :
    Elaboration I A where
  Types := Ty A H J
  countable_types := fun _ => inferInstance
  prior := ⟨rawPrior (Sig A J) H (Priv A J), v.nonneg, v.summable, v.total⟩
  positive_marginal := v.positive
  payoff := perturbed g W H J
  payoff_bounded := v.bounded

/-- P4. Validity of the data for the constructed elaboration. -/
def ConstructionStatement (g : BaseGame I A) (W : ℝ) (H J : ℕ) : Prop :=
  0 < J → ValidData g W H J

/-- P5. `lem:a_elaboration`, including the characterization of
`η`-normal types and the probability estimate in its proof. -/
def ElaborationStatement (g : BaseGame I A) (W : ℝ) (H J : ℕ) : Prop :=
  (∀ i, Nonempty (A i)) → 0 < W → 0 < J → ∀ v : ValidData g W H J,
    let E := gameA g W H J v
    E.IsFinite ∧
    (∀ (η : ℝ) (i : I) (ti : Ty A H J i),
      E.IsEtaNormal g η i ti ↔ ∀ a : A i, |shock W i a ti| ≤ η) ∧
    (∀ η : ℝ, 0 < η →
      E.prior.eventMass {t | ∃ i, ¬ E.IsEtaNormal g η i (t i)} ≤
        (dimA A : ℝ) * W ^ 2 / (4 * ((H : ℝ) + 1) * η ^ 2)) ∧
    (∀ ε η : ℝ, 0 < ε → 0 < η →
      (dimA A : ℝ) * W ^ 2 / (4 * ε * η ^ 2) ≤ (H : ℝ) + 1 →
      E.IsEpsilonEtaElaboration g ε η)

end KM.PartA
