import KM.NoisePrior
import KM.FiniteBNE

/-! A finite observation/payoff specification gives an actual elaboration
on the existing player set. This is infrastructure for the actuator state
construction; it does not yet enumerate the actuator's fresh types/states. -/
noncomputable section
namespace KM.FiniteStateBuilder
open scoped BigOperators
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
  {T : I → Type} [∀ i, Fintype (T i)] {Ω : Type} [Fintype Ω]

local instance stateBuilderDecidableEq : DecidableEq I := Classical.decEq I
local instance stateBuilderPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def atomPayoff (observe : Ω → ∀ i, T i)
    (u : I → ActionProfile I A → Ω → ℝ) (i : I) (a : ActionProfile I A)
    (t : ∀ i, T i) : ℝ :=
  if h : ∃ ω, observe ω = t then u i a h.choose else 0

theorem atomPayoff_at_atom (observe : Ω → ∀ i, T i) (hinj : Function.Injective observe)
    (u : I → ActionProfile I A → Ω → ℝ) (i : I) (a : ActionProfile I A) (ω : Ω) :
    atomPayoff observe u i a (observe ω) = u i a ω := by
  unfold atomPayoff
  rw [dif_pos ⟨ω, rfl⟩]
  congr 1
  exact hinj (Exists.choose_spec (show ∃ w, observe w = observe ω from ⟨ω, rfl⟩))

theorem atomPayoff_bounded (observe : Ω → ∀ i, T i)
    (u : I → ActionProfile I A → Ω → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i a t, |atomPayoff observe u i a t| ≤ M := by
  classical
  let M := ∑ i, ∑ a, ∑ ω, |u i a ω|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro i a t
  unfold atomPayoff
  split_ifs with h
  · calc
      |u i a h.choose| ≤ ∑ ω, |u i a ω| :=
        Finset.single_le_sum (f := fun ω => |u i a ω|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ h.choose)
      _ ≤ ∑ b, ∑ ω, |u i b ω| := Finset.single_le_sum (f := fun b => ∑ ω, |u i b ω|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ _)
      _ ≤ M := by
        exact Finset.single_le_sum (f := fun j => ∑ b, ∑ ω, |u j b ω|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
          (Finset.mem_univ i)
  · simpa using hM

def build (p : DiscreteProb Ω) (observe : Ω → ∀ i, T i)
    (hreach : ∀ i tᵢ, ∃ ω, observe ω i = tᵢ ∧ 0 < p ω)
    (u : I → ActionProfile I A → Ω → ℝ) : Elaboration I A where
  Types := T
  countable_types := fun _ => inferInstance
  prior := NoisePrior.pushforward p observe
  positive_marginal := by
    intro i tᵢ
    unfold typeMarginal
    rw [NoisePrior.pushforward_eventMass]
    obtain ⟨ω, hω, hp⟩ := hreach i tᵢ
    exact NoisePrior.eventMass_pos_of_point p _ hω hp
  payoff := atomPayoff observe u
  payoff_bounded := atomPayoff_bounded observe u

variable (p : DiscreteProb Ω) (observe : Ω → ∀ i, T i)
  (hreach : ∀ i tᵢ, ∃ ω, observe ω i = tᵢ ∧ 0 < p ω)
  (u : I → ActionProfile I A → Ω → ℝ)

instance build_types_fintype (i : I) : Fintype ((build p observe hreach u).Types i) :=
  inferInstanceAs (Fintype (T i))

theorem build_finite : (build p observe hreach u).IsFinite := fun _ => inferInstance

theorem build_prior_at_atom (hinj : Function.Injective observe) (ω : Ω) :
    (build p observe hreach u).prior (observe ω) = p ω := by
  classical
  simp only [build, NoisePrior.pushforward, NoisePrior.ofFinite, NoisePrior.pushMass]
  simp only [hinj.eq_iff]
  simp

theorem build_prior_pos_iff (t : ∀ i, T i) :
    0 < (build p observe hreach u).prior t ↔ ∃ ω, observe ω = t ∧ 0 < p ω := by
  classical
  simp only [build, NoisePrior.pushforward, NoisePrior.ofFinite, NoisePrior.pushMass]
  rw [Finset.sum_pos_iff_of_nonneg (fun w _ => by split_ifs; exact p.nonneg w; exact le_rfl)]
  constructor
  · rintro ⟨ω, _, hω⟩
    split_ifs at hω with he
    · exact ⟨ω, he, hω⟩
    · exact (lt_irrefl _ hω).elim
  · rintro ⟨ω, he, hp⟩
    exact ⟨ω, Finset.mem_univ _, by simpa only [if_pos he] using hp⟩

/-- Exact normality tests every supported original or added atom and every
full action profile. No part of the added state space is omitted. -/
theorem build_normal_iff (hinj : Function.Injective observe) (g : BaseGame I A)
    (i : I) (tᵢ : T i) :
    (build p observe hreach u).IsNormal g i tᵢ ↔
      ∀ ω, observe ω i = tᵢ → 0 < p ω → ∀ a, u i a ω = g i a := by
  constructor
  · intro hn ω hω hp a
    have h := hn (observe ω) hω (by rwa [build_prior_at_atom p observe hreach u hinj]) a
    simpa only [build, atomPayoff_at_atom observe hinj] using h
  · intro hn t ht hp a
    obtain ⟨ω, hω, hpω⟩ := (build_prior_pos_iff p observe hreach u t).mp hp
    subst t
    change atomPayoff observe u i a (observe ω) = g i a
    rw [atomPayoff_at_atom observe hinj]
    exact hn ω ht hpω a

theorem build_bne_exists [∀ i, Nonempty (A i)] :
    ∃ σ, (build p observe hreach u).IsBNE σ :=
  (build p observe hreach u).bne_exists (build_finite p observe hreach u)

theorem build_expectation (f : (∀ i, T i) → ℝ) :
    (∑ t, (build p observe hreach u).prior t * f t) = ∑ ω, p ω*f (observe ω) :=
  NoisePrior.pushMass_sum p.mass observe f

theorem build_outcome (σ : (build p observe hreach u).Strategy) (a : ActionProfile I A) :
    (build p observe hreach u).outcomeMass σ a =
      ∑ ω, p ω * ∏ i, σ i (observe ω i) (a i) := by
  unfold Elaboration.outcomeMass
  rw [tsum_fintype]
  exact build_expectation p observe hreach u _

theorem build_payoffAtState_at_atom (hinj : Function.Injective observe)
    (σ : (build p observe hreach u).Strategy) (i : I) (b : A i) (ω : Ω) :
    (build p observe hreach u).payoffAtState σ i b (observe ω) =
      ∑ a : (build p observe hreach u).OpponentAction i,
        (∏ j : {j : I // j ≠ i}, σ j (observe ω j) (a j)) *
          u i ((build p observe hreach u).insertAction i b a) ω := by
  unfold Elaboration.payoffAtState
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  exact atomPayoff_at_atom observe hinj u i _ ω

theorem build_marginal (i : I) (tᵢ : T i) :
    (build p observe hreach u).marginal i tᵢ =
      ∑ ω, if observe ω i = tᵢ then p ω else 0 := by
  unfold Elaboration.marginal typeMarginal
  change (NoisePrior.pushforward p observe).eventMass {t | t i = tᵢ} = _
  rw [NoisePrior.pushforward_eventMass]
  simp only [DiscreteProb.eventMass, tsum_fintype, Set.mem_preimage, Set.mem_setOf_eq]

/-- The atomwise unnormalized payoff expression equals the actual typewise
numerator. The own mixed strategy does not occur in the opponent product. -/
theorem build_interimNumerator (hinj : Function.Injective observe)
    (σ : (build p observe hreach u).Strategy) (i : I) (tᵢ : T i) (b : A i) :
    (∑' t, (build p observe hreach u).interimNumerator σ i tᵢ b t) =
      ∑ ω, if observe ω i = tᵢ then p ω *
        (∑ a : (build p observe hreach u).OpponentAction i,
          (∏ j : {j : I // j ≠ i}, σ j (observe ω j) (a j)) *
            u i ((build p observe hreach u).insertAction i b a) ω) else 0 := by
  classical
  rw [tsum_fintype]
  have h := build_expectation p observe hreach u
    (fun t => if t i = tᵢ then (build p observe hreach u).payoffAtState σ i b t else 0)
  simp only [mul_ite, mul_zero] at h
  change (∑ t, if t i = tᵢ then (build p observe hreach u).prior t *
    (build p observe hreach u).payoffAtState σ i b t else 0) = _
  rw [h]
  simp_rw [build_payoffAtState_at_atom p observe hreach u hinj]

#print axioms build_interimNumerator

#print axioms build_normal_iff
#print axioms build_bne_exists
#print axioms build_outcome
end KM.FiniteStateBuilder
