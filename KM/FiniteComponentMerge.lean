import KM.FiniteStateBuilder
import KM.FiniteExtensionTransfer

/-! Finite components sharing original types, with private tagged helpers.
The prior is a pushforward of a disjoint atom union, so collisions between
all-original states add mass. Original payoffs are freely assigned globally. -/
noncomputable section
namespace KM.FiniteComponentMerge
open scoped BigOperators
variable {I K : Type} [Fintype I] [Fintype K]
  {A O : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]
  (E : K → Elaboration I A) [∀ k i, Fintype ((E k).Types i)]
  (original : ∀ k i, O i → (E k).Types i)
local instance mergeIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance mergePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Helper (k : K) (i : I) := {t : (E k).Types i // t ∉ Set.range (original k i)}
abbrev Types (i : I) := O i ⊕ (Σ k, Helper E original k i)
abbrev State := ∀ i, Types E original i
abbrev Atom := Σ k, (E k).State

def embedType (k : K) (i : I) (t : (E k).Types i) : Types E original i :=
  if h : t ∈ Set.range (original k i) then .inl h.choose else .inr ⟨k, t, h⟩
def embedState (k : K) (t : (E k).State) : State E original :=
  fun i => embedType E original k i (t i)
def observe (a : Atom E) : State E original := embedState E original a.1 a.2

variable (hinj : ∀ k i, Function.Injective (original k i))

include hinj in
theorem embedType_original (k : K) (i : I) (o : O i) :
    embedType E original k i (original k i o) = .inl o := by
  unfold embedType
  rw [dif_pos ⟨o,rfl⟩]
  congr 1
  exact hinj k i (Exists.choose_spec (show original k i o ∈ Set.range (original k i) from ⟨o,rfl⟩))

theorem embedType_helper (k : K) (i : I) (t : Helper E original k i) :
    embedType E original k i t.val = .inr ⟨k,t⟩ := by
  simp only [embedType, dif_neg t.property]

theorem embedType_injective (k : K) (i : I) :
    Function.Injective (embedType E original k i) := by
  intro t u h
  unfold embedType at h
  split_ifs at h with ht hu hu
  · have hc := Sum.inl.inj h
    exact (Exists.choose_spec ht).symm.trans ((congrArg (original k i) hc).trans (Exists.choose_spec hu))
  · have hc := (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
    have : (⟨t,ht⟩ : Helper E original k i) = ⟨u,hu⟩ := eq_of_heq hc
    exact congrArg Subtype.val this

theorem embedState_injective (k : K) : Function.Injective (embedState E original k) := by
  intro t u h
  funext i
  exact embedType_injective E original k i (congrFun h i)

theorem embedType_helper_tag (l k : K) (i : I) (t : (E l).Types i)
    (h : Helper E original k i)
    (he : embedType E original l i t = .inr ⟨k,h⟩) : l = k := by
  unfold embedType at he
  split_ifs at he
  have hs := congrArg Sigma.fst (Sum.inr.inj he)
  exact hs

theorem embedType_same_helper_iff (k : K) (i : I) (t : (E k).Types i)
    (h : Helper E original k i) :
    embedType E original k i t = .inr ⟨k,h⟩ ↔ t = h.val := by
  rw [← embedType_helper E original k i h]
  exact (embedType_injective E original k i).eq_iff

variable (q : DiscreteProb K)

def atomPrior : DiscreteProb (Atom E) := NoisePrior.ofFinite
  (fun a => q a.1 * (E a.1).prior a.2) ⟨fun a => mul_nonneg (q.nonneg _) ((E _).prior.nonneg _), by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, DiscreteProb.finite_total, mul_one]
    ⟩

def prior : DiscreteProb (State E original) :=
  NoisePrior.pushforward (atomPrior E q) (observe E original)

theorem prior_expectation (f : State E original → ℝ) :
    (∑ t, prior E original q t * f t) =
      ∑ k, q k * ∑ t, (E k).prior t * f (embedState E original k t) := by
  change (∑ t, NoisePrior.pushMass (atomPrior E q).mass (observe E original) t * f t) = _
  rw [NoisePrior.pushMass_sum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ t, (q k * (E k).prior t) * f (embedState E original k t)) = _
  simp only [Finset.mul_sum, mul_assoc]

/-- The global original payoff table may depend on every merged state. -/
def payoff (u : I → ActionProfile I A → State E original → ℝ)
    (i : I) (a : ActionProfile I A) (t : State E original) : ℝ :=
  match t i with
  | .inl _ => u i a t
  | .inr h => FiniteStateBuilder.atomPayoff (embedState E original h.1)
      (fun i a t => (E h.1).payoff i a t) i a t

theorem payoff_bounded (u : I → ActionProfile I A → State E original → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i a t, |payoff E original u i a t| ≤ M := by
  let M := ∑ i, ∑ a, ∑ t, |payoff E original u i a t|
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro i a t
  calc
    |payoff E original u i a t| ≤ ∑ t, |payoff E original u i a t| :=
      Finset.single_le_sum (f := fun t => |payoff E original u i a t|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
    _ ≤ ∑ a, ∑ t, |payoff E original u i a t| :=
      Finset.single_le_sum (f := fun a => ∑ t, |payoff E original u i a t|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ a)
    _ ≤ M := Finset.single_le_sum
      (f := fun i => ∑ a, ∑ t, |payoff E original u i a t|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
      (Finset.mem_univ i)



theorem component_reachable (k : K) (i : I) (ti : (E k).Types i) :
    ∃ t : (E k).State, t i = ti ∧ 0 < (E k).prior t := by
  have h := (E k).positive_marginal i ti
  change 0 < ∑' t, if t i = ti then (E k).prior t else 0 at h
  rw [tsum_fintype] at h
  obtain ⟨t, _, ht⟩ := (Finset.sum_pos_iff_of_nonneg (fun t _ => by split_ifs; exact (E k).prior.nonneg t; exact le_rfl)).mp h
  split_ifs at ht with he
  · exact ⟨t,he,ht⟩
  · exact (lt_irrefl 0 ht).elim

include hinj in
theorem reachable (hq : ∀ k, 0 < q k) (i : I) (ti : Types E original i) :
    ∃ a : Atom E, observe E original a i = ti ∧ 0 < atomPrior E q a := by
  cases ti with
  | inl o =>
    have hsum : 0 < ∑ k, q k := by rw [q.finite_total]; norm_num
    obtain ⟨k,_,hk⟩ := (Finset.sum_pos_iff_of_nonneg (fun k _ => q.nonneg k)).mp hsum
    obtain ⟨t,ht,hp⟩ := component_reachable E k i (original k i o)
    refine ⟨⟨k,t⟩, ?_, mul_pos hk hp⟩
    change embedType E original k i (t i) = _
    rw [ht, embedType_original E original hinj]
  | inr h =>
    obtain ⟨t,ht,hp⟩ := component_reachable E h.1 i h.2.val
    refine ⟨⟨h.1,t⟩, ?_, mul_pos (hq h.1) hp⟩
    change embedType E original h.1 i (t i) = _
    rw [ht, embedType_helper E original]

variable (hq : ∀ k, 0 < q k)

def game (u : I → ActionProfile I A → State E original → ℝ) : Elaboration I A where
  Types := Types E original
  countable_types := fun _ => inferInstance
  prior := prior E original q
  positive_marginal := by
    intro i ti
    unfold typeMarginal
    change 0 < (NoisePrior.pushforward (atomPrior E q) (observe E original)).eventMass _
    rw [NoisePrior.pushforward_eventMass]
    obtain ⟨a,ha,hp⟩ := reachable E original hinj q hq i ti
    exact NoisePrior.eventMass_pos_of_point _ _ ha hp
  payoff := payoff E original u
  payoff_bounded := payoff_bounded E original u

variable (u : I → ActionProfile I A → State E original → ℝ)

instance game_types_fintype (i : I) :
    Fintype ((game E original hinj q hq u).Types i) :=
  inferInstanceAs (Fintype (Types E original i))

theorem game_finite : (game E original hinj q hq u).IsFinite := fun _ => inferInstance

theorem game_bne_exists [∀ i, Nonempty (A i)] :
    ∃ σ, (game E original hinj q hq u).IsBNE σ :=
  (game E original hinj q hq u).bne_exists (game_finite E original hinj q hq u)

def restriction (σ : (game E original hinj q hq u).Strategy) (k : K) : (E k).Strategy :=
  fun i t => σ i (embedType E original k i t)

theorem restriction_original (σ : (game E original hinj q hq u).Strategy)
    (k : K) (i : I) (o : O i) :
    restriction E original hinj q hq u σ k i (original k i o) = σ i (.inl o) := by
  unfold restriction
  rw [embedType_original E original hinj]

theorem payoff_original (i : I) (o : O i) (t : State E original)
    (ht : t i = .inl o) (a : ActionProfile I A) :
    (game E original hinj q hq u).payoff i a t = u i a t := by
  change payoff E original u i a t = _
  simp only [payoff,ht]

theorem original_normal (g : BaseGame I A) (i : I) (o : O i)
    (hu : ∀ t, t i = .inl o → 0 < prior E original q t → ∀ a, u i a t = g i a) :
    (game E original hinj q hq u).IsNormal g i (.inl o) := by
  intro t ht hp a
  rw [payoff_original E original hinj q hq u i o t ht]
  exact hu t ht hp a

theorem payoff_at_helper_atom (k : K) (i : I) (t : (E k).State)
    (ht : t i ∉ Set.range (original k i)) (a : ActionProfile I A) :
    (game E original hinj q hq u).payoff i a (embedState E original k t) =
      (E k).payoff i a t := by
  change payoff E original u i a (embedState E original k t) = _
  have he : embedState E original k t i = .inr ⟨k,⟨t i,ht⟩⟩ :=
    embedType_helper E original k i ⟨t i,ht⟩
  simp only [payoff,he]
  exact FiniteStateBuilder.atomPayoff_at_atom (embedState E original k)
    (embedState_injective E original k) (fun i a t => (E k).payoff i a t) i a t

end KM.FiniteComponentMerge
