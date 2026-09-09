import KM.FeedbackComparison
import KM.ProductTV

/-!
# Actual canonical action laws and all-equilibrium TV bounds

Source: `260908main5.tex`, lines 693–700 and 737–747. The shared path is
averaged outside the full product of independently date-averaged controls.
-/
noncomputable section
namespace KM.ConditionalComparison
open NoisePrior NoiseMoments TimeAgentFeedback TimeAgentDynamics
open scoped BigOperators

variable {I : Type} [Fintype I] {Act : I → Type} [∀ i, Fintype (Act i)]
  [∀ i, Nonempty (Act i)]
local instance feedbackDiameterIDecidableEq : DecidableEq I := Classical.decEq _
local instance feedbackDiameterCoordinateDecidableEq : DecidableEq (Coordinate I Act) := Classical.decEq _

def actualBehavior {N : ℕ} (x : Strategy I Act N)
    (i : I) (k : Fin N) (ω : Path I Act N) (a : Act i) : ℝ := x.val ⟨i,observe ω k⟩ a

def canonicalControl {N : ℕ} (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act) (ω : Path I Act N) (k : Fin N) : StateSpace I Act :=
  Analysis.feedbackDrift η (v (k.val/(N : ℝ)) (canonicalForward ν v (Analysis.feedbackDrift η) ω k.val))

def canonicalBehavior {N : ℕ} (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act)
    (i : I) (k : Fin N) (ω : Path I Act N) (a : Act i) : ℝ := canonicalControl ν η v ω k ⟨i,a⟩

/-- The canonical full law is fixed without any candidate strategy. -/
def canonicalLaw (N : ℕ) (ν η : ℝ) (v : ℝ → StateSpace I Act → StateSpace I Act) :
    ActionProfile I Act → ℝ :=
  sharedPathDateLaw (pathPrior N).mass (fun _ : I => dateWeight N) (canonicalBehavior ν η v)

theorem actualBehavior_probability {N : ℕ} (x : Strategy I Act N)
    (i : I) (k : Fin N) (ω : Path I Act N) : IsProbability (actualBehavior x i k ω) :=
  x.property ⟨i,observe ω k⟩

theorem canonicalBehavior_probability {N : ℕ} (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act)
    (i : I) (k : Fin N) (ω : Path I Act N) : IsProbability (canonicalBehavior ν η v i k ω) :=
  Analysis.feedbackDrift_simplexes η _ i

theorem canonicalLaw_probability {N : ℕ} (hN : 0 < N) (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act) : IsProbability (canonicalLaw N ν η v) := by
  apply sharedPathDateLaw_isProbability
  · exact ⟨(pathPrior N).nonneg,(pathPrior N).finite_total⟩
  · intro i
    exact uniformDateWeight_isProbability hN
  · exact canonicalBehavior_probability ν η v

theorem canonicalLaw_full_date_formula (N : ℕ) (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act) (a : ActionProfile I Act) :
    canonicalLaw N ν η v a = ∑ ω : Path I Act N, pathPrior N ω *
      ∑ k : I → Fin N, ∏ i, dateWeight N (k i)*canonicalBehavior ν η v i (k i) ω (a i) :=
  sharedPathDateLaw_eq_full_date_sampling _ _ _ _

/-- Equality with the actual common-prior outcome definition, for all actions. -/
theorem outcomeLaw_eq_sharedPathDateLaw {N : ℕ} (hN : 0 < N) (x : Strategy I Act N) :
    outcomeLaw hN x = sharedPathDateLaw (pathPrior N).mass (fun _ : I => dateWeight N) (actualBehavior x) := by
  funext a
  rw [outcomeLaw_eq_path_average]
  rfl

theorem sum_action_cards_mul (r : ℝ) :
    (∑ i : I, (Fintype.card (Act i) : ℝ)*r) = (Fintype.card (Coordinate I Act) : ℝ)*r := by
  rw [← Finset.sum_mul,Fintype.card_sigma,Nat.cast_sum]

/-- A uniform bound on the full Euclidean control vector gives the explicit
TV radius d*r/2 for the actual full action law. -/
theorem outcomeLaw_tv_le_of_control_bound {N : ℕ} (hN : 0 < N) (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act) (x : Strategy I Act N) {r : ℝ}
    (hcontrol : ∀ (k : Fin N) (ω : Path I Act N), ‖control x ω k-canonicalControl ν η v ω k‖ ≤ r) :
    tv (outcomeLaw hN x) (canonicalLaw N ν η v) ≤ (Fintype.card (Coordinate I Act) : ℝ)*r/2 := by
  rw [outcomeLaw_eq_sharedPathDateLaw]
  have hc (i : I) (k : Fin N) (ω : Path I Act N) (a : Act i) :
      |actualBehavior x i k ω a-canonicalBehavior ν η v i k ω a| ≤ r := by
    have he := PiLp.norm_apply_le (control x ω k-canonicalControl ν η v ω k) ⟨i,a⟩
    change |actualBehavior x i k ω a-canonicalBehavior ν η v i k ω a| ≤ _ at he
    exact he.trans (hcontrol k ω)
  have ht := sharedPathDateLaw_tv_le_of_coordinate_bound
    (w := (pathPrior N).mass) ⟨(pathPrior N).nonneg,(pathPrior N).finite_total⟩
    (fun _ : I => uniformDateWeight_isProbability hN) (actualBehavior x) (canonicalBehavior ν η v)
    (actualBehavior_probability x) (canonicalBehavior_probability ν η v) (fun _ => r) hc
  simpa only [← Finset.sum_div,sum_action_cards_mul] using ht

abbrev FeedbackCandidates (N : ℕ) (V : StateSpace I Act → StateSpace I Act) (ν η : ℝ) :=
  {x : Strategy I Act N // IsFeedbackEquilibrium V ν η x}

def feedbackRadiusAt {N : ℕ} (hN : 0 < N) (V : StateSpace I Act → StateSpace I Act)
    (ν η : ℝ) (v : ℝ → StateSpace I Act → StateSpace I Act) : ℝ :=
  sSup (Set.range fun x : FeedbackCandidates N V ν η => tv (outcomeLaw hN x.val) (canonicalLaw N ν η v))

def feedbackDiameterAt {N : ℕ} (hN : 0 < N) (V : StateSpace I Act → StateSpace I Act) (ν η : ℝ) : ℝ :=
  sSup (Set.range fun p : FeedbackCandidates N V ν η × FeedbackCandidates N V ν η =>
    tv (outcomeLaw hN p.1.val) (outcomeLaw hN p.2.val))

theorem feedbackCandidates_nonempty {N : ℕ} (hN : 0 < N)
    (V : StateSpace I Act → StateSpace I Act) (hV : Continuous V) (ν η : ℝ) :
    Nonempty (FeedbackCandidates N V ν η) := by
  obtain ⟨x,hx⟩ := feedback_equilibrium_exists hN V hV ν η
  exact ⟨⟨x,hx⟩⟩

theorem feedbackRadiusAt_bddAbove {N : ℕ} (hN : 0 < N)
    (V : StateSpace I Act → StateSpace I Act) (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act) :
    BddAbove (Set.range fun x : FeedbackCandidates N V ν η =>
      tv (outcomeLaw hN x.val) (canonicalLaw N ν η v)) := by
  refine ⟨1, ?_⟩
  rintro y ⟨x,rfl⟩
  exact tv_le_one (outcomeLaw_probability hN x.val) (canonicalLaw_probability hN ν η v)

theorem outcomeLaw_le_feedbackRadiusAt {N : ℕ} (hN : 0 < N)
    (V : StateSpace I Act → StateSpace I Act) (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act)
    (x : Strategy I Act N) (hx : IsFeedbackEquilibrium V ν η x) :
    tv (outcomeLaw hN x) (canonicalLaw N ν η v) ≤ feedbackRadiusAt hN V ν η v :=
  le_csSup (feedbackRadiusAt_bddAbove hN V ν η v) ⟨⟨x,hx⟩,rfl⟩

theorem feedbackRadiusAt_nonneg {N : ℕ} (hN : 0 < N)
    (V : StateSpace I Act → StateSpace I Act) (hV : Continuous V) (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act) : 0 ≤ feedbackRadiusAt hN V ν η v := by
  obtain ⟨x,hx⟩ := feedback_equilibrium_exists hN V hV ν η
  exact (tv_nonneg _ _).trans (outcomeLaw_le_feedbackRadiusAt hN V ν η v x hx)

theorem feedbackDiameterAt_nonneg {N : ℕ} (hN : 0 < N)
    (V : StateSpace I Act → StateSpace I Act) (hV : Continuous V) (ν η : ℝ) :
    0 ≤ feedbackDiameterAt hN V ν η := by
  obtain ⟨x,hx⟩ := feedback_equilibrium_exists hN V hV ν η
  have hbd : BddAbove (Set.range fun p : FeedbackCandidates N V ν η × FeedbackCandidates N V ν η =>
      tv (outcomeLaw hN p.1.val) (outcomeLaw hN p.2.val)) := by
    refine ⟨1, ?_⟩
    rintro y ⟨p,rfl⟩
    exact tv_le_one (outcomeLaw_probability hN p.1.val) (outcomeLaw_probability hN p.2.val)
  have he := le_csSup hbd (Set.mem_range_self (⟨x,hx⟩,⟨x,hx⟩))
  simpa only [tv_self] using he

theorem feedbackLaw_bounds_from_control {N : ℕ} (hN : 0 < N)
    (V : StateSpace I Act → StateSpace I Act) (hV : Continuous V) (ν η : ℝ)
    (v : ℝ → StateSpace I Act → StateSpace I Act) {r : ℝ}
    (hcontrol : ∀ x : Strategy I Act N, IsFeedbackEquilibrium V ν η x →
      ∀ (k : Fin N) (ω : Path I Act N), ‖control x ω k-canonicalControl ν η v ω k‖ ≤ r) :
    (∀ x : Strategy I Act N, IsFeedbackEquilibrium V ν η x →
      tv (outcomeLaw hN x) (canonicalLaw N ν η v) ≤ (Fintype.card (Coordinate I Act) : ℝ)*r/2) ∧
    feedbackRadiusAt hN V ν η v ≤ (Fintype.card (Coordinate I Act) : ℝ)*r/2 ∧
    feedbackDiameterAt hN V ν η ≤ (Fintype.card (Coordinate I Act) : ℝ)*r := by
  letI := feedbackCandidates_nonempty hN V hV ν η
  have hr (x : Strategy I Act N) (hx : IsFeedbackEquilibrium V ν η x) :=
    outcomeLaw_tv_le_of_control_bound hN ν η v x (hcontrol x hx)
  refine ⟨hr, ?_, ?_⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro y ⟨x,rfl⟩
    exact hr x.val x.property
  · apply csSup_le (Set.range_nonempty _)
    rintro y ⟨⟨x,x'⟩,rfl⟩
    have ht := tv_triangle (outcomeLaw hN x.val) (canonicalLaw N ν η v) (outcomeLaw hN x'.val)
    rw [tv_symm (canonicalLaw N ν η v) (outcomeLaw hN x'.val)] at ht
    linarith [hr x.val x.property,hr x'.val x'.property]

def controlComparisonConstant (d n : ℕ) (ν η β L Hs Ht Hd Hm HM : ℝ) : ℝ :=
  (1+((1/(2*η))*L)*Real.exp ((1/(2*η))*L))*(1/(2*η))*
    (Real.exp (2*(L*(1/(2*η))))*consistencyBound d ν β (Real.sqrt n) Hs Ht Hd Hm HM)

def comparisonDiameterConstant (d n : ℕ) (ν η β L Hs Ht Hd Hm HM : ℝ) : ℝ :=
  (d : ℝ)*controlComparisonConstant d n ν η β L Hs Ht Hd Hm HM

theorem comparisonDiameterConstant_nonneg (d n : ℕ) {ν η β L Hs Ht Hd Hm HM : ℝ}
    (hν : 0 ≤ ν) (hη : 0 < η) (hL : 0 ≤ L)
    (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht) (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM) :
    0 ≤ comparisonDiameterConstant d n ν η β L Hs Ht Hd Hm HM := by
  have hC := consistencyBound_nonneg d hν (Real.sqrt_nonneg n) hHs hHt hHd hHm hHM (β := β)
  unfold comparisonDiameterConstant controlComparisonConstant
  positivity

theorem terminalMap_continuous (V : StateSpace I Act → StateSpace I Act)
    (v : ℝ → StateSpace I Act → StateSpace I Act)
    (hterminal : ∀ z, v 1 z = V z)
    (hspace : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (v t)) : Continuous V := by
  have he : V = v 1 := funext (fun z => (hterminal z).symm)
  rw [he]
  exact (hspace 1 ⟨zero_le_one,le_refl 1⟩).continuous

/-- The actual full action laws, canonical radius supremum and all-pairs
 diameter supremum, with only the displayed PDE/regularity inputs remaining. -/
theorem actual_feedback_law_diameter_bound {N : ℕ} (hN : 0 < N)
    [∀ i, Nonempty (Act i)] (V : StateSpace I Act → StateSpace I Act)
    (v vt : ℝ → StateSpace I Act → StateSpace I Act)
    {ν η β L Hs Ht Hd Hm HM : ℝ}
    (hν : 0 ≤ ν) (hη : 0 < η) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (hHs : 0 ≤ Hs) (hHt : 0 ≤ Ht) (hHd : 0 ≤ Hd) (hHm : 0 ≤ Hm) (hHM : 0 ≤ HM)
    (hsmall : (1/(N : ℝ))*(L*(1/(2*η))) ≤ 1/2)
    (hterminal : ∀ z, v 1 z = V z)
    (hgradient : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (v t) z‖ ≤ L)
    (hspace : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (v t))
    (hholder : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y z,
      ‖fderiv ℝ (fderiv ℝ (v t)) y-fderiv ℝ (fderiv ℝ (v t)) z‖ ≤ Hs*‖y-z‖^β)
    (hderiv : ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun r => v r z) (vt t z) (Set.Icc (0 : ℝ) 1) t)
    (htHolder : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖vt s z-vt t z‖ ≤ Ht*|s-t|^(β/2))
    (hfirst : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (v s) z-fderiv ℝ (v t) z‖ ≤ Hd*|s-t|^(β/2))
    (hsecond : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (fderiv ℝ (v s)) z-fderiv ℝ (fderiv ℝ (v t)) z‖ ≤ Hm*|s-t|^(β/2))
    (hHessian : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, ‖fderiv ℝ (fderiv ℝ (v t)) z‖ ≤ HM)
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
      vt t z+fderiv ℝ (v t) z (Analysis.feedbackDrift η (v t z))+
        (ν^2/2) • InnerProductSpace.laplacian (v t) z = 0) :
    let Ctv := comparisonDiameterConstant (Fintype.card (Coordinate I Act)) (Fintype.card I)
      ν η β L Hs Ht Hd Hm HM
    (∀ x : Strategy I Act N, IsFeedbackEquilibrium V ν η x →
      tv (outcomeLaw hN x) (canonicalLaw N ν η v) ≤ (Ctv/2)*(1/(N : ℝ))^(β/2)) ∧
    feedbackRadiusAt hN V ν η v ≤ (Ctv/2)*(1/(N : ℝ))^(β/2) ∧
    feedbackDiameterAt hN V ν η ≤ Ctv*(1/(N : ℝ))^(β/2) := by
  dsimp only
  let Cc := controlComparisonConstant (Fintype.card (Coordinate I Act)) (Fintype.card I)
    ν η β L Hs Ht Hd Hm HM
  have hc (x : Strategy I Act N) (hx : IsFeedbackEquilibrium V ν η x)
      (k : Fin N) (ω : Path I Act N) :
      ‖control x ω k-canonicalControl ν η v ω k‖ ≤ Cc*(1/(N : ℝ))^(β/2) := by
    have h := (actual_feedback_full_comparison hN V v vt hν hη hβ hβ1 hL
      hHs hHt hHd hHm hHM hsmall hterminal hgradient hspace hholder hderiv htHolder
      hfirst hsecond hHessian hpde x hx).2.2 k ω
    dsimp only [canonicalControl]
    apply h.trans_eq
    dsimp only [Cc,controlComparisonConstant]
    ring
  have hout := feedbackLaw_bounds_from_control hN V (terminalMap_continuous V v hterminal hspace)
    ν η v hc
  have hr : (Fintype.card (Coordinate I Act) : ℝ)*(Cc*(1/(N : ℝ))^(β/2))/2 =
      (comparisonDiameterConstant (Fintype.card (Coordinate I Act)) (Fintype.card I)
        ν η β L Hs Ht Hd Hm HM/2)*(1/(N : ℝ))^(β/2) := by
    dsimp only [comparisonDiameterConstant,Cc]
    ring
  have hd : (Fintype.card (Coordinate I Act) : ℝ)*(Cc*(1/(N : ℝ))^(β/2)) =
      comparisonDiameterConstant (Fintype.card (Coordinate I Act)) (Fintype.card I)
        ν η β L Hs Ht Hd Hm HM*(1/(N : ℝ))^(β/2) := by
    dsimp only [comparisonDiameterConstant,Cc]
    ring
  rw [hr,hd] at hout
  exact hout

end KM.ConditionalComparison
