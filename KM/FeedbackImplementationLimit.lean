import KM.HelperIncentives
import KM.FeedbackExistence
import KM.BestResponseLimit

/-! The actual BNE support condition passes to every limit of original
restrictions once uniform numerator approximation has been constructed.
This is an explicitly conditional implementation bridge, not an actuator
existence result. The approximation and target-ranking inputs remain visible. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KM.FeedbackImplementation
open Filter Topology
open scoped BigOperators
variable {I : Type} [Fintype I] {A T : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (T i)]

abbrev OriginalStrategy (I : Type) (A T : I → Type) [∀ i, Fintype (A i)] :=
  FeedbackExistence.strategySet (fun c : (i : I) × T i => A c.1)

def originalRestriction (E : Elaboration I A) (ι : ∀ i, T i → E.Types i)
    (σ : E.Strategy) : OriginalStrategy I A T :=
  ⟨fun c a => σ c.1 (ι c.1 c.2) a,fun c =>
    ⟨(σ c.1 (ι c.1 c.2)).nonneg,(σ c.1 (ι c.1 c.2)).finite_total⟩⟩

theorem original_coordinate_continuous (c : (i : I) × T i) (a : A c.1) :
    Continuous (fun x : OriginalStrategy I A T => x.val c a) :=
  (continuous_apply a).comp ((continuous_apply c).comp continuous_subtype_val)

theorem bne_scaled_numerator_support (E : Elaboration I A) (ι : ∀ i, T i → E.Types i)
    (σ : E.Strategy) (hσ : E.IsBNE σ) {scale : ℝ} (hscale : 0 < scale)
    (c : (i : I) × T i) (a : A c.1) (ha : 0 < (originalRestriction E ι σ).val c a)
    (b : A c.1) :
    scale*E.expectedPayoffNumerator σ c.1 (ι c.1 c.2) b ≤
      scale*E.expectedPayoffNumerator σ c.1 (ι c.1 c.2) a := by
  exact mul_le_mul_of_nonneg_left
    ((E.interimPayoff_le_iff_numerator_le σ c.1 (ι c.1 c.2) b a).mp
      (hσ c.1 (ι c.1 c.2) a ha b)) hscale.le

/-- A uniform approximation error vanishing along the full implementation
sequence vanishes along every strictly increasing subsequence too. -/
theorem numerator_limit_of_uniform_approximation
    (E : ℕ → Elaboration I A) (ι : ∀ l i, T i → (E l).Types i)
    (scale err : ℕ → ℝ)
    (H : OriginalStrategy I A T → ∀ c : (i : I) × T i, A c.1 → ℝ)
    (hH : ∀ c a, Continuous (fun x => H x c a))
    (herr : Tendsto err atTop (𝓝 0))
    (happrox : ∀ l σ, (E l).IsBNE σ → ∀ c a,
      |scale l*(E l).expectedPayoffNumerator σ c.1 (ι l c.1 c.2) a-
        H (originalRestriction (E l) (ι l) σ) c a| ≤ err l)
    (σ : ∀ l, (E l).Strategy) (hσ : ∀ l, (E l).IsBNE (σ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (x : OriginalStrategy I A T)
    (hx : Tendsto (fun n => originalRestriction (E (φ n)) (ι (φ n)) (σ (φ n))) atTop (𝓝 x))
    (c : (i : I) × T i) (a : A c.1) :
    Tendsto (fun n => scale (φ n)*(E (φ n)).expectedPayoffNumerator (σ (φ n))
      c.1 (ι (φ n) c.1 c.2) a) atTop (𝓝 (H x c a)) := by
  have he := herr.comp hφ.tendsto_atTop
  have htarget := ((hH c a).tendsto x).comp hx
  have hsub : Tendsto (fun n => scale (φ n)*(E (φ n)).expectedPayoffNumerator (σ (φ n))
      c.1 (ι (φ n) c.1 c.2) a-
      H (originalRestriction (E (φ n)) (ι (φ n)) (σ (φ n))) c a) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ he
    intro n
    simpa only [Real.norm_eq_abs] using happrox (φ n) (σ (φ n)) (hσ (φ n)) c a
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hsub.add htarget

/-- Proposition (c)'s quantifiers, with actual BNE and actual original
restriction. Every BNE selection, every strictly increasing subsequence,
and every limit work. Uniform numerator approximation and exact target
maximizers must still be obtained from the concrete construction. -/
theorem every_bne_subsequence_limit
    (E : ℕ → Elaboration I A) (ι : ∀ l i, T i → (E l).Types i)
    (scale err : ℕ → ℝ) (hscale : ∀ l, 0 < scale l)
    (H w : OriginalStrategy I A T → ∀ c : (i : I) × T i, A c.1 → ℝ)
    (hH : ∀ c a, Continuous (fun x => H x c a))
    (herr : Tendsto err atTop (𝓝 0))
    (happrox : ∀ l σ, (E l).IsBNE σ → ∀ c a,
      |scale l*(E l).expectedPayoffNumerator σ c.1 (ι l c.1 c.2) a-
        H (originalRestriction (E l) (ι l) σ) c a| ≤ err l)
    (hmax : ∀ x c a, (∀ b, H x c b ≤ H x c a) ↔ (∀ b, w x c b ≤ w x c a))
    (σ : ∀ l, (E l).Strategy) (hσ : ∀ l, (E l).IsBNE (σ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (x : OriginalStrategy I A T)
    (hx : Tendsto (fun n => originalRestriction (E (φ n)) (ι (φ n)) (σ (φ n))) atTop (𝓝 x)) :
    ∀ c, Regularization.supportMax (x.val c) (w x c) := by
  intro c a ha
  apply (hmax x c a).mp
  apply support_max_preserved_in_limit
    (fun n b => (originalRestriction (E (φ n)) (ι (φ n)) (σ (φ n))).val c b)
    (fun n b => scale (φ n)*(E (φ n)).expectedPayoffNumerator (σ (φ n)) c.1 (ι (φ n) c.1 c.2) b)
    (x.val c) (H x c)
    (fun b => ((original_coordinate_continuous c b).tendsto x).comp hx)
    (numerator_limit_of_uniform_approximation E ι scale err H hH herr happrox σ hσ φ hφ x hx c)
    (fun n b hb a' => bne_scaled_numerator_support (E (φ n)) (ι (φ n)) (σ (φ n))
      (hσ (φ n)) (hscale (φ n)) c b hb a') a ha

#print axioms numerator_limit_of_uniform_approximation
#print axioms every_bne_subsequence_limit
end KM.FeedbackImplementation
