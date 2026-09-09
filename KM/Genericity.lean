import KM.Targets

/-! `eq:exceptional_set` in the full payoff space, source lines 995–1007.
The other players' payoff entries remain free coordinates throughout. -/

noncomputable section
open MeasureTheory

namespace KM

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
local instance genericityDecidableEq : DecidableEq I := Classical.decEq I

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem combineAction_injective (i : I) : Function.Injective
    (fun ac : A i × OpponentProfile A i => combineAction i ac.1 ac.2) := by
  intro x y h
  apply Prod.ext
  · simpa [combineAction] using congrFun h i
  · funext j
    simpa [combineAction, j.property] using congrFun h j

def gameVariable (i : I) :
    Geometry.PayoffVariable (Fintype.card (A i)) (Fintype.card (OpponentProfile A i)) →
      I × ActionProfile I A :=
  fun ac => (i, combineAction i ((Fintype.equivFin (A i)).symm ac.1)
    ((Fintype.equivFin (OpponentProfile A i)).symm ac.2))

theorem gameVariable_injective (i : I) : Function.Injective (gameVariable (A := A) i) := by
  intro x y h
  have h' :
      ((Fintype.equivFin (A i)).symm x.1,
        (Fintype.equivFin (OpponentProfile A i)).symm x.2) =
      ((Fintype.equivFin (A i)).symm y.1,
        (Fintype.equivFin (OpponentProfile A i)).symm y.2) :=
    combineAction_injective (A := A) i (congrArg Prod.snd h)
  apply Prod.ext
  · exact (Fintype.equivFin (A i)).symm.injective (congrArg Prod.fst h')
  · exact (Fintype.equivFin (OpponentProfile A i)).symm.injective (congrArg Prod.snd h')

def globalPolynomial (i : I)
    (p : Geometry.PayoffPolynomial (Fintype.card (A i))
      (Fintype.card (OpponentProfile A i))) : MvPolynomial (I × ActionProfile I A) ℝ :=
  MvPolynomial.rename (gameVariable i) p

theorem globalPolynomial_ne_zero (i : I)
    (p : Geometry.PayoffPolynomial (Fintype.card (A i))
      (Fintype.card (OpponentProfile A i))) (hp : p ≠ 0) :
    globalPolynomial i p ≠ 0 := by
  intro h
  apply hp
  exact (MvPolynomial.rename_injective (gameVariable i) (gameVariable_injective i))
    (by simpa [globalPolynomial] using h)

theorem globalPolynomial_eval (g : BaseGame I A) (i : I)
    (p : Geometry.PayoffPolynomial (Fintype.card (A i))
      (Fintype.card (OpponentProfile A i))) :
    MvPolynomial.eval (fun ia => g ia.1 ia.2) (globalPolynomial i p) =
      Geometry.polynomialValue (gameMatrix g i) p := by
  simp [globalPolynomial, MvPolynomial.eval_rename, Geometry.polynomialValue,
    gameVariable, gameMatrix, Function.comp_def]

theorem game_polynomial_zero_set_null (i : I)
    (p : Geometry.PayoffPolynomial (Fintype.card (A i))
      (Fintype.card (OpponentProfile A i))) (hp : p ≠ 0) :
    volume {g : BaseGame I A | Geometry.polynomialValue (gameMatrix g i) p = 0} = 0 := by
  have h := Geometry.mvPolynomial_matrix_zero_set_null (globalPolynomial i p)
    (globalPolynomial_ne_zero i p hp)
  simpa only [globalPolynomial_eval] using h

theorem local_exceptional_cylinder_null (i : I) :
    volume {g : BaseGame I A | gameMatrix g i ∈ Geometry.exceptionalSet _ _} = 0 := by
  have heq : {g : BaseGame I A | gameMatrix g i ∈ Geometry.exceptionalSet _ _} =
      ⋃ s : Geometry.RowSelection (Fintype.card (A i)) (Fintype.card (OpponentProfile A i)),
      ⋃ (_ : Geometry.determinantPolynomial s ≠ 0),
      {g : BaseGame I A |
        Geometry.polynomialValue (gameMatrix g i) (Geometry.determinantPolynomial s) = 0} := by
    ext g
    simp only [Geometry.exceptionalSet, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨s, hs, h⟩
    · rintro ⟨s, hs, h⟩
      exact ⟨s, hs, h⟩
  rw [heq]
  exact measure_iUnion_null fun s => measure_iUnion_null fun hs =>
    game_polynomial_zero_set_null i _ hs

theorem pure_tie_cylinder_null (i : I) :
    volume {g : BaseGame I A | gameMatrix g i ∈ Geometry.pureTieSet _ _} = 0 := by
  have heq : {g : BaseGame I A | gameMatrix g i ∈ Geometry.pureTieSet _ _} =
      ⋃ a : Fin (Fintype.card (A i)), ⋃ b : Fin (Fintype.card (A i)),
      ⋃ (_ : a ≠ b), ⋃ c : Fin (Fintype.card (OpponentProfile A i)),
        {g : BaseGame I A | gameMatrix g i a c = gameMatrix g i b c} := by
    ext g
    simp only [Geometry.pureTieSet, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨a, b, hab, c, h⟩
      exact ⟨a, b, hab, c, h⟩
    · rintro ⟨a, b, hab, c, h⟩
      exact ⟨a, b, hab, c, h⟩
  rw [heq]
  apply measure_iUnion_null
  intro a
  apply measure_iUnion_null
  intro b
  apply measure_iUnion_null
  intro hab
  apply measure_iUnion_null
  intro c
  let p : Geometry.PayoffPolynomial (Fintype.card (A i))
      (Fintype.card (OpponentProfile A i)) := MvPolynomial.X (a, c) - MvPolynomial.X (b, c)
  have hp : p ≠ 0 := by
    intro h
    have he : (a, c) = (b, c) := MvPolynomial.X_injective (sub_eq_zero.mp h)
    exact hab (congrArg Prod.fst he)
  simpa [p, Geometry.polynomialValue, sub_eq_zero] using game_polynomial_zero_set_null i p hp

/-- The exact exceptional set from `eq:exceptional_set` is Lebesgue null in
the full finite game's payoff space. -/
theorem exceptionalGames_null : volume (exceptionalGames (I := I) (A := A)) = 0 := by
  have heq : exceptionalGames (I := I) (A := A) =
      (⋃ i, {g : BaseGame I A | gameMatrix g i ∈ Geometry.pureTieSet _ _}) ∪
      (⋃ i, {g : BaseGame I A | gameMatrix g i ∈ Geometry.exceptionalSet _ _}) := by
    ext g
    simp [exceptionalGames]
  rw [heq]
  apply measure_union_null
  · exact measure_iUnion_null pure_tie_cylinder_null
  · exact measure_iUnion_null local_exceptional_cylinder_null

#print axioms exceptionalGames_null

end KM
