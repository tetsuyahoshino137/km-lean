import KM.FiniteStateBuilder

/-! Finite state specifications whose type spaces contain exactly the observed
labels. This removes unreachable dummy labels without adding strategic players. -/
noncomputable section
namespace KM.TrimmedFiniteStateBuilder
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  {T : I → Type} [∀ i, Fintype (T i)] {Ω : Type} [Fintype Ω]

abbrev Types (observe : Ω → ∀ i, T i) (i : I) := Set.range (fun ω => observe ω i)

instance types_fintype (observe : Ω → ∀ i, T i) (i : I) : Fintype (Types observe i) :=
  Fintype.ofFinite _

def observation (observe : Ω → ∀ i, T i) (ω : Ω) : ∀ i, Types observe i :=
  fun i => ⟨observe ω i, ω, rfl⟩

theorem observation_injective (observe : Ω → ∀ i, T i) (hinj : Function.Injective observe) :
    Function.Injective (observation observe) := by
  intro ω η h
  apply hinj
  funext i
  exact congrArg Subtype.val (congrFun h i)

/-- Every label which occurs, even at a zero-probability atom, has a positive
occurrence elsewhere. This is checked for each concrete layout. -/
def LocallyPositive (p : DiscreteProb Ω) (observe : Ω → ∀ i, T i) : Prop :=
  ∀ ω i, ∃ η, observe η i = observe ω i ∧ 0 < p η

theorem reachable (p : DiscreteProb Ω) (observe : Ω → ∀ i, T i)
    (hpos : LocallyPositive p observe) :
    ∀ i ti, ∃ ω, observation observe ω i = ti ∧ 0 < p ω := by
  rintro i ⟨ti, ω, rfl⟩
  obtain ⟨η, he, hp⟩ := hpos ω i
  exact ⟨η, Subtype.ext he, hp⟩

def build (p : DiscreteProb Ω) (observe : Ω → ∀ i, T i)
    (hpos : LocallyPositive p observe)
    (u : I → ActionProfile I A → Ω → ℝ) : Elaboration I A :=
  FiniteStateBuilder.build p (observation observe) (reachable p observe hpos) u

variable (p : DiscreteProb Ω) (observe : Ω → ∀ i, T i)
  (hpos : LocallyPositive p observe) (u : I → ActionProfile I A → Ω → ℝ)

instance build_types_fintype (i : I) : Fintype ((build p observe hpos u).Types i) :=
  inferInstanceAs (Fintype (Types observe i))

theorem build_finite : (build p observe hpos u).IsFinite := fun _ => inferInstance

theorem prior_at_atom (hinj : Function.Injective observe) (ω : Ω) :
    (build p observe hpos u).prior (observation observe ω) = p ω :=
  FiniteStateBuilder.build_prior_at_atom p (observation observe) (reachable p observe hpos)
    u (observation_injective observe hinj) ω

theorem normal_iff (hinj : Function.Injective observe) (g : BaseGame I A)
    (i : I) (ti : Types observe i) :
    (build p observe hpos u).IsNormal g i ti ↔
      ∀ ω, observe ω i = ti.val → 0 < p ω → ∀ a, u i a ω = g i a := by
  unfold build
  rw [FiniteStateBuilder.build_normal_iff p (observation observe) (reachable p observe hpos)
    u (observation_injective observe hinj)]
  simp only [observation, Subtype.ext_iff]

end KM.TrimmedFiniteStateBuilder
