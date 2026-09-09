import KM.FeedbackActuatorSequence
import KM.FeedbackActuatorNumerators

/-! Actual finite realization sequence. All simultaneous output and numerator
approximation inputs are discharged by the constructed actuator family.
The fixed correction output mass does not tend to zero; only the residual
internal mass does. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.FeedbackRealization
open Filter Topology TimeAgentFeedback FeedbackActuatorFamily FeedbackActuatorMergedInputs
  FeedbackActuatorSequence FeedbackActuatorNumerators
open scoped BigOperators
variable {I : Type} [Fintype I] [Nontrivial I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Nontrivial (A i)] {N : ℕ}
local instance realizationIndexDecidableEq : DecidableEq I := Classical.decEq I
local instance realizationPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance realizationOpponentDecidableEq (R : I) :
    DecidableEq (QuantileExtension.Opponent R) := fun a b => Classical.propDecidable (a=b)

theorem exists_actual_feedback_realization
    (hN : 0 < N) (S : Set (Types I A N)) (a₀ high low : ∀ i, A i)
    (hhigh : ∀ i, high i ≠ low i) (g : BaseGame I A)
    (V : StateSpace I A → StateSpace I A) (ν η : ℝ)
    (M : Agent I A N → ℝ) (hM : ∀ c, 0 ≤ M c) (lam : ℝ) (hlam : 0 < lam)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (hrcont : ∀ c, Continuous (r c)) (hrprob : ∀ c x, IsProbability (r c x))
    (hqcont : ∀ c a, Continuous (fun x => q c x a))
    (hqprob : ∀ c x a, 0 < q c x a ∧ q c x a < 1)
    (hencode : ∀ c x a, 2*M c*(q c x a-1/2)=
      feedback V ν η x c a-feedback V ν η x c (a₀ c.1)) :
    ∃ (E : ℕ → Elaboration I A)
      (ι : ∀ l i, Types I A N → (E l).Types i) (Λ τ err : ℕ → ℝ),
      (∀ l, (E l).IsFinite ∧ (∀ i, Function.Injective (ι l i)) ∧
        0 ≤ Λ l ∧ 0 ≤ τ l ∧
        Λ l = RealizationMassAccounting.outputMass (commonPrior N hN) (fun _ => S)
          (fun i => Fintype.card (A i)) lam + τ l ∧
        (∀ t : I → Types I A N, (E l).prior (fun i => ι l i (t i)) =
          commonPrior N hN t/(1+Λ l)) ∧
        (∀ i t, t ∈ S → (E l).IsNormal g i (ι l i t)) ∧
        (∃ σ, (E l).IsBNE σ)) ∧
      Tendsto τ atTop (𝓝 0) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ l σ, (E l).IsBNE σ → ∀ (c : Agent I A N) (a : A c.1),
        |(1+Λ l)*(E l).expectedPayoffNumerator σ c.1 (ι l c.1 c.2) a -
          FeedbackIdealScores.idealScores hN g V ν η S lam r a₀
            (FeedbackImplementation.originalRestriction (E l) (ι l) σ) c a| ≤ err l := by
  obtain ⟨P,haux,hτlim,hZpos,hZeq,hgame⟩ := exists_actual_sequence hN S a₀ high low lam hlam
    hhigh r q hrcont hrprob hqcont hqprob
  let τ : ℕ → ℝ := fun l => ∑ k, mixWeight S a₀ k * auxMass S a₀ k (P l k)
  let B := RealizationMassAccounting.outputMass (commonPrior N hN) (fun _ => S)
    (fun i => Fintype.card (A i)) lam
  have hB : 0 ≤ B := by
    rw [show B = ∑ k, physicalMass hN S a₀ lam k from (sum_physicalMass hN S a₀ lam).symm]
    exact Finset.sum_nonneg (fun k _ => (physicalMass_pos hN S a₀ hlam k).le)
  let Λ : ℕ → ℝ := fun l => B+τ l
  let err : ℕ → ℝ := fun l => payoffBound g M * (internalTolerance l + 2*B*outputTolerance l)
  let u := fun l => payoffTable hN S a₀ high low g M lam hlam (P l)
  let E : ℕ → Elaboration I A := fun l => actualGame hN S a₀ high low g M lam hlam (P l)
  let ι : ∀ l i, Types I A N → (E l).Types i :=
    fun l => originalEmbedding hN S a₀ high low lam hlam (P l) (u l)
  have hZ (l : ℕ) : mergedNormalizer hN S a₀ lam (P l) = 1+Λ l := by
    rw [hZeq l]
    dsimp only [Λ,B,τ]
    ring
  refine ⟨E,ι,Λ,τ,err,?_,hτlim,?_,?_⟩
  · intro l
    obtain ⟨hfin,hinj,hprior,_hmarg,hbne,_hout⟩ := hgame l (u l)
    have ht : 0 ≤ τ l := weighted_internal_nonneg hN S a₀ (P l)
    refine ⟨hfin,hinj,add_nonneg hB ht,ht,rfl,?_,?_,hbne⟩
    · intro t
      exact (hprior t).trans (by rw [hZ l])
    · intro i t ht
      exact actual_good_normal hN S a₀ high low g M lam hlam (P l) i t ht
  · have he := fixed_error_tendsto (payoffBound g M*(2*B)) (payoffBound g M)
    convert he using 1
    funext l
    dsimp only [err]
    ring
  · intro l σ hσ c a
    have htv := (hgame l (u l)).2.2.2.2.2 σ hσ
    have he := actual_numerator_error hN S a₀ high low g M lam hlam (P l) r q σ
      hhigh hM V ν η hencode (outputTolerance l) (internalTolerance l)
      (outputTolerance_pos l).le (internalTolerance_pos l).le (haux l).le
      (fun k => by
        convert (htv k).le using 1
        exact congrArg (fun ft : Fintype (OpponentProfile A (agent S a₀ k).1) =>
          @tv _ ft _ _) (Subsingleton.elim _ _)) c.1 c.2 a
    rw [hZ l] at he
    simpa only [sum_physicalMass, E,ι,u,err,B] using he

/-- Main-theorem instance with the actual good set and the source's exact
n-player mass constants. The good-event probability and output-mass estimate
are proved for the actual noise prior, not assumed in this statement. -/
theorem exists_noise_feedback_realization (hN : 0 < N)
    (a₀ high low : ∀ i, A i) (hhigh : ∀ i, high i ≠ low i)
    (g : BaseGame I A) (V : StateSpace I A → StateSpace I A)
    (L ν η s C : ℝ) (hL : 0 ≤ L) (hν : 0 ≤ ν) (hη : 0 ≤ η)
    (hs : 0 < s) (hC : 0 < C) (m : ℕ) (hm : ∀ i, Fintype.card (A i) ≤ m)
    (M : Agent I A N → ℝ) (hM : ∀ c, 0 ≤ M c)
    (r : ∀ c : Agent I A N, Strategy I A N → OpponentProfile A c.1 → ℝ)
    (q : ∀ c : Agent I A N, Strategy I A N → A c.1 → ℝ)
    (hrcont : ∀ c, Continuous (r c)) (hrprob : ∀ c x, IsProbability (r c x))
    (hqcont : ∀ c a, Continuous (fun x => q c x a))
    (hqprob : ∀ c x a, 0 < q c x a ∧ q c x a < 1)
    (hencode : ∀ c x a, 2*M c*(q c x a-1/2)=
      feedback V ν η x c a-feedback V ν η x c (a₀ c.1)) :
    ∃ (E : ℕ → Elaboration I A)
      (ι : ∀ l i, Types I A N → (E l).Types i) (Λ τ err : ℕ → ℝ),
      (∀ l, (E l).IsFinite ∧ (∀ i, Function.Injective (ι l i)) ∧
        0 ≤ Λ l ∧ 0 ≤ τ l ∧
        Λ l ≤ realizationD (Fintype.card I) C*(s+2*η) +
          (realizationK (Fintype.card I) m-1)*
            badTypeBound (Fintype.card I) L ν (Fintype.card (Coordinate I A)) s + τ l ∧
        (∀ t : I → Types I A N, (E l).prior (fun i => ι l i (t i)) =
          commonPrior N hN t/(1+Λ l)) ∧
        (∀ i t, t ∈ GoodTypes.goodSet (D := Coordinate I A) (N := N) L ν s → (E l).IsNormal g i (ι l i t)) ∧
        (∃ σ, (E l).IsBNE σ)) ∧
      Tendsto τ atTop (𝓝 0) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ l σ, (E l).IsBNE σ → ∀ (c : Agent I A N) (a : A c.1),
        |(1+Λ l)*(E l).expectedPayoffNumerator σ c.1 (ι l c.1 c.2) a -
          FeedbackIdealScores.idealScores hN g V ν η (GoodTypes.goodSet (D := Coordinate I A) (N := N) L ν s)
            (2*C*(s+2*η)) r a₀
            (FeedbackImplementation.originalRestriction (E l) (ι l) σ) c a| ≤ err l := by
  have hκ : 0 < s+2*η := by linarith
  have hlam : 0 < 2*C*(s+2*η) := by positivity
  obtain ⟨E,ι,Λ,τ,err,hprops,hτ,herr,ha⟩ := exists_actual_feedback_realization (I := I) (A := A) (N := N)
    hN (GoodTypes.goodSet (D := Coordinate I A) (N := N) L ν s) a₀ high low hhigh g V ν η M hM (2*C*(s+2*η)) hlam
    r q hrcont hrprob hqcont hqprob hencode
  refine ⟨E,ι,Λ,τ,err,?_,hτ,herr,ha⟩
  intro l
  obtain ⟨hfin,hinj,hΛ,hτ,hmass,hprior,hnormal,hbne⟩ := hprops l
  refine ⟨hfin,hinj,hΛ,hτ,?_,hprior,hnormal,hbne⟩
  rw [hmass]
  apply add_le_add_right
  have hbound := RealizationMassAccounting.actual_noise_outputMass_bound (I := I)
    (D := Coordinate I A) (C := C) (κ := s+2*η) (L := L) (ν := ν) (s := s)
    hN (fun i => Fintype.card (A i))
    (fun i => ⟨Fintype.card_pos_iff.mpr inferInstance,hm i⟩) hC.le hκ.le hL hν hs
  refine le_trans (le_of_eq ?_) hbound
  exact congrArg (fun ft : ∀ i : I, Fintype (Types I A N) =>
    @RealizationMassAccounting.outputMass I _ (fun _ => Types I A N) ft
      (commonPrior N hN) (fun _ => GoodTypes.goodSet (D := Coordinate I A) (N := N) L ν s)
      (fun i => Fintype.card (A i)) (2*C*(s+2*η))) (Subsingleton.elim _ _)

#print axioms exists_actual_feedback_realization
#print axioms exists_noise_feedback_realization
end KM.FeedbackRealization
