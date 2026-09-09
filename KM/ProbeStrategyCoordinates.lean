import KM.ProbeStrategyDomain
import KM.FeedbackImplementationLimit

/-! Exact coordinate conversion between the probe/circuit domain and the
ordinary product of all original-type mixed-action simplexes. -/
noncomputable section
namespace KM.ProbeStrategyCoordinates
open scoped BigOperators
variable {I : Type} [Fintype I] {O A : I → Type}
  [∀ i, Fintype (O i)] [∀ i, Fintype (A i)]
local instance probeStrategyCoordinatesIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance probeStrategyCoordinatesPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

def coordinate (R i : I) (t : O i) (a : A i) : ProbeNetwork.Coordinate O A R :=
  if h : i=R then .inl (h ▸ t,h ▸ a) else .inr ⟨⟨⟨i,h⟩,t⟩,a⟩

@[simp] theorem coordinate_own (R : I) (t : O R) (a : A R) :
    coordinate R R t a = .inl (t,a) := by simp [coordinate]

@[simp] theorem coordinate_other (R : I) (i : {i : I // i ≠ R}) (t : O i) (a : A i) :
    coordinate R i t a = .inr ⟨⟨i,t⟩,a⟩ := by simp [coordinate,i.property]

def strategyOfPoint (R : I) (z : ProbeNetwork.strategyDomain O A R) :
    FeedbackImplementation.OriginalStrategy I A O := by
  refine ⟨fun c a => z.val (coordinate R c.1 c.2 a), ?_⟩
  intro c
  rcases c with ⟨i,t⟩
  constructor
  · intro a
    exact z.property.1.1.1 _
  · by_cases hi : i=R
    · subst i
      simpa only [coordinate_own] using z.property.1.2 t
    · simpa only [coordinate, dif_neg hi] using z.property.2 ⟨⟨i,hi⟩,t⟩

theorem strategyOfPoint_continuous (R : I) :
    Continuous (strategyOfPoint (O := O) (A := A) R) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro c
  apply continuous_pi
  intro a
  exact (continuous_apply _).comp continuous_subtype_val

def pointOfStrategy (R : I) (x : FeedbackImplementation.OriginalStrategy I A O) :
    ProbeNetwork.strategyDomain O A R := by
  let z : ProbeNetwork.Coordinate O A R → ℝ
    | .inl (t,a) => x.val ⟨R,t⟩ a
    | .inr ⟨s,a⟩ => x.val ⟨s.1,s.2⟩ a
  refine ⟨z,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩⟩
  · intro c
    cases c with
    | inl c => exact (x.property ⟨R,c.1⟩).1 c.2
    | inr c => exact (x.property ⟨c.1.1,c.1.2⟩).1 c.2
  · intro c
    have hprob (i : I) (t : O i) : IsProbability (x.val ⟨i,t⟩) := x.property ⟨i,t⟩
    have hle (i : I) (t : O i) (a : A i) : x.val ⟨i,t⟩ a ≤ 1 := by
      rw [← (hprob i t).2]
      exact Finset.single_le_sum (fun b _ => (hprob i t).1 b) (Finset.mem_univ a)
    cases c with
    | inl c => exact hle R c.1 c.2
    | inr c => exact hle c.1.1 c.1.2 c.2
  · intro t
    exact (x.property ⟨R,t⟩).2
  · intro s
    exact (x.property ⟨s.1,s.2⟩).2

theorem strategyOfPoint_pointOfStrategy (R : I)
    (x : FeedbackImplementation.OriginalStrategy I A O) :
    strategyOfPoint R (pointOfStrategy R x) = x := by
  apply Subtype.ext
  funext c a
  rcases c with ⟨i,t⟩
  by_cases hi : i=R
  · subst i
    simp [strategyOfPoint,coordinate,pointOfStrategy]
  · simp [strategyOfPoint,coordinate,pointOfStrategy,hi]

theorem pointOfStrategy_strategyOfPoint (R : I) (z : ProbeNetwork.strategyDomain O A R) :
    pointOfStrategy R (strategyOfPoint R z) = z := by
  apply Subtype.ext
  funext c
  cases c with
  | inl c => simp [strategyOfPoint,coordinate,pointOfStrategy]
  | inr c => simp [strategyOfPoint,coordinate,pointOfStrategy,c.1.1.property]

/-- This equality identifies the actual embedded original strategy, not an
arbitrary new simplex profile or a selected equilibrium. -/
theorem strategyOfPoint_originalRestriction (R : I) (E : Elaboration I A)
    (ι : ∀ i, O i → E.Types i) (σ : E.Strategy) (z : ProbeNetwork.strategyDomain O A R)
    (hown : ∀ t a, z.val (.inl (t,a)) = σ R (ι R t) a)
    (hother : ∀ (s : ManyGateNetwork.Source O R) a,
      z.val (.inr ⟨s,a⟩) = σ s.1 (ι s.1 s.2) a) :
    strategyOfPoint R z = FeedbackImplementation.originalRestriction E ι σ := by
  apply Subtype.ext
  funext c a
  rcases c with ⟨i,t⟩
  by_cases hi : i=R
  · subst i
    simpa only [strategyOfPoint,coordinate_own] using hown t a
  · simpa only [strategyOfPoint,coordinate,dif_neg hi] using hother ⟨⟨i,hi⟩,t⟩ a

#print axioms strategyOfPoint_continuous
#print axioms strategyOfPoint_originalRestriction
end KM.ProbeStrategyCoordinates
