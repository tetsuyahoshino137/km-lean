import KM.Corollary
import KM.ExceptionalSet

/-! Exact targets, with the manuscript's explicit exceptional set.
These declarations are propositions and a conditional implication, not proofs
of outcome determinacy or of nullity. -/
noncomputable section
namespace KM
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
local instance targetsDecidableEq : DecidableEq I := Classical.decEq I

abbrev OpponentProfile (A : I → Type) (i : I) := ∀ j : {j : I // j ≠ i}, A j

def combineAction (i : I) (b : A i) (c : OpponentProfile A i) : ActionProfile I A := by
  classical
  intro j
  exact if h : j = i then h.symm ▸ b else c ⟨j, h⟩

/-- An arbitrary finite enumeration only labels the rows and columns.
The columns are full opponent profiles, not product beliefs. -/
def gameMatrix (g : BaseGame I A) (i : I) :
    Geometry.PayoffMatrix (Fintype.card (A i)) (Fintype.card (OpponentProfile A i)) :=
  fun a c => g i (combineAction i ((Fintype.equivFin (A i)).symm a)
    ((Fintype.equivFin (OpponentProfile A i)).symm c))

/-- `eq:exceptional_set`, lines 995–1006: the tie hyperplanes and precisely
the retained row-labelled determinant zero sets, allowing all other payoffs
to vary freely. -/
def exceptionalGames : Set (BaseGame I A) :=
  {g | (∃ i, gameMatrix g i ∈ Geometry.pureTieSet _ _) ∨
       ∃ i, gameMatrix g i ∈ Geometry.exceptionalSet _ _}

def PaperActionHypothesis : Prop := ∀ i, 2 ≤ Fintype.card (A i)

/-- The complete main-theorem statement, still an open proof obligation. -/
def MainTheoremStatement : Prop :=
  PaperActionHypothesis (I := I) (A := A) →
  ∀ g : BaseGame I A, g ∉ exceptionalGames → OutcomeDeterminacy g

/-- The corollary statement under the same action-set scope and same Z. -/
def CorollaryStatement : Prop :=
  PaperActionHypothesis (I := I) (A := A) →
  ∀ g : BaseGame I A, g ∉ exceptionalGames →
    Set.Subsingleton {a : ActionProfile I A | KMRobust g a}

theorem corollaryStatement_of_mainTheoremStatement
    (hmain : MainTheoremStatement (I := I) (A := A)) :
    CorollaryStatement (I := I) (A := A) := by
  intro hA g hg
  exact atMostOneRobust_of_outcomeDeterminacy g (hmain hA g hg)

theorem generic_local_exclusions {g : BaseGame I A} (hg : g ∉ exceptionalGames)
    (i : I) : gameMatrix g i ∉ Geometry.exceptionalSet _ _ ∧
      gameMatrix g i ∉ Geometry.pureTieSet _ _ := by
  constructor
  · intro h; exact hg (Or.inr ⟨i, h⟩)
  · intro h; exact hg (Or.inl ⟨i, h⟩)

#print axioms corollaryStatement_of_mainTheoremStatement
end KM
