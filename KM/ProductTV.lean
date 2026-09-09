import KM.TotalVariation
import KM.Model

/-!
# Products and shared-path mixtures of finite action laws

Source: `260908main5.tex`, lines 737–747 and 753.
Conditional products are averaged over a common path only after the product
is formed. No independence across that common path is asserted.
-/

noncomputable section

namespace KM

open scoped BigOperators

variable {A : Type*} [Fintype A]

/-- TV convexity under a common finite nonnegative mixing measure. -/
theorem tv_actionMeasure_le {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (p q : Ω → A → ℝ) (hw : ∀ ω, 0 ≤ w ω) :
    tv (actionMeasure w p) (actionMeasure w q) ≤ ∑ ω, w ω * tv (p ω) (q ω) := by
  have hpoint (a : A) : |actionMeasure w p a - actionMeasure w q a| ≤
      ∑ ω, w ω * |p ω a - q ω a| := by
    calc
      |actionMeasure w p a - actionMeasure w q a| =
          |∑ ω, w ω * (p ω a - q ω a)| := by
        simp only [actionMeasure, mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ ω, |w ω * (p ω a - q ω a)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω, w ω * |p ω a - q ω a| := by
        simp only [abs_mul, abs_of_nonneg (hw _)]
  have hsum : (∑ a, |actionMeasure w p a - actionMeasure w q a|) ≤
      ∑ ω, w ω * ∑ a, |p ω a - q ω a| := by
    calc
      (∑ a, |actionMeasure w p a - actionMeasure w q a|) ≤
          ∑ a, ∑ ω, w ω * |p ω a - q ω a| := Finset.sum_le_sum fun a _ => hpoint a
      _ = ∑ ω, w ω * ∑ a, |p ω a - q ω a| := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
  unfold tv
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith

theorem tv_actionMeasure_le_uniform {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : IsProbability w) (p q : Ω → A → ℝ) {r : ℝ}
    (hclose : ∀ ω, tv (p ω) (q ω) ≤ r) :
    tv (actionMeasure w p) (actionMeasure w q) ≤ r := by
  calc
    tv (actionMeasure w p) (actionMeasure w q) ≤ ∑ ω, w ω * tv (p ω) (q ω) :=
      tv_actionMeasure_le w p q hw.1
    _ ≤ ∑ ω, w ω * r := Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (hclose ω) (hw.1 ω)
    _ = r := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- An explicit coordinate bound, avoiding an unproved norm-equivalence
constant: coordinate error ≤r implies TV ≤card(A)·r/2. -/
theorem tv_le_of_coordinate_bound (p q : A → ℝ) {r : ℝ}
    (hclose : ∀ a, |p a - q a| ≤ r) :
    tv p q ≤ (Fintype.card A : ℝ) * r / 2 := by
  unfold tv
  have h : (∑ a, |p a - q a|) ≤ (Fintype.card A : ℝ) * r := by
    calc
      (∑ a, |p a - q a|) ≤ ∑ _a : A, r := Finset.sum_le_sum fun a _ => hclose a
      _ = _ := by simp
  linarith

theorem coordinate_abs_le_euclidean_norm (p q : A → ℝ) (a : A) :
    |p a - q a| ≤ ‖(WithLp.toLp 2 (p - q) : EuclideanSpace ℝ A)‖ := by
  simpa only [Real.norm_eq_abs] using
    (PiLp.norm_apply_le (WithLp.toLp 2 (p - q) : EuclideanSpace ℝ A) a)

/-- An explicit L²-to-TV bound for the source's Euclidean control blocks. -/
theorem tv_le_card_mul_euclidean_norm (p q : A → ℝ) :
    tv p q ≤ (Fintype.card A : ℝ) *
      ‖(WithLp.toLp 2 (p - q) : EuclideanSpace ℝ A)‖ / 2 :=
  tv_le_of_coordinate_bound p q (coordinate_abs_le_euclidean_norm p q)

theorem uniformDateWeight_isProbability {N : ℕ} (hN : 0 < N) :
    IsProbability (fun _ : Fin N => (1 : ℝ) / N) := by
  have hreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · intro k
    positivity
  · simp [hreal]

/-- TV of uniform date averages is at most the uniform average of TVs. -/
theorem tv_uniform_date_average_le {N : ℕ} (p q : Fin N → A → ℝ) :
    tv (fun a => (∑ k, p k a) / (N : ℝ)) (fun a => (∑ k, q k a) / (N : ℝ)) ≤
      (∑ k, tv (p k) (q k)) / (N : ℝ) := by
  have h := tv_actionMeasure_le (fun _ : Fin N => (1 : ℝ) / N) p q
    (fun _ => by positivity)
  have heq (f : Fin N → A → ℝ) : actionMeasure (fun _ : Fin N => (1 : ℝ) / N) f =
      fun a => (∑ k, f k a) / (N : ℝ) := by
    funext a
    simp only [actionMeasure, one_div_mul_eq_div, ← Finset.sum_div]
  rw [heq p, heq q] at h
  simpa only [one_div_mul_eq_div, ← Finset.sum_div] using h

section Product

variable {I : Type*} {B : I → Type*} [Fintype I] [∀ i, Fintype (B i)]

local instance productTVDecidableEq : DecidableEq I := Classical.decEq I

/-- A product action law at one fixed history/path. -/
def jointLaw (p : ∀ i, B i → ℝ) : (∀ i, B i) → ℝ := fun a => ∏ i, p i (a i)

theorem jointLaw_isProbability {p : ∀ i, B i → ℝ}
    (hp : ∀ i, IsProbability (p i)) : IsProbability (jointLaw p) := by
  constructor
  · intro a
    exact Finset.prod_nonneg fun i _ => (hp i).1 (a i)
  · unfold jointLaw
    rw [← Fintype.prod_sum]
    simp only [fun i => (hp i).2, Finset.prod_const_one]

/-- Replacing just one coordinate changes product TV by exactly its marginal
TV, since the other marginal laws all have mass one. -/
theorem jointLaw_tv_eq_single {p q : ∀ i, B i → ℝ} (i : I)
    (hp : ∀ j, IsProbability (p j)) (hoff : ∀ j, j ≠ i → p j = q j) :
    tv (jointLaw p) (jointLaw q) = tv (p i) (q i) := by
  have hpoint (a : ∀ j, B j) : |jointLaw p a - jointLaw q a| =
      ∏ j, if j = i then |p j (a j) - q j (a j)| else p j (a j) := by
    have hp_prod := Finset.prod_erase_mul Finset.univ (fun j => p j (a j)) (Finset.mem_univ i)
    have hq_prod := Finset.prod_erase_mul Finset.univ (fun j => q j (a j)) (Finset.mem_univ i)
    have hrest : (∏ j ∈ Finset.univ.erase i, q j (a j)) =
        ∏ j ∈ Finset.univ.erase i, p j (a j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hoff j (Finset.mem_erase.mp hj).1]
    have hfactor := Finset.prod_erase_mul Finset.univ
      (fun j => if j = i then |p j (a j) - q j (a j)| else p j (a j)) (Finset.mem_univ i)
    have hfactorrest : (∏ j ∈ Finset.univ.erase i,
        if j = i then |p j (a j) - q j (a j)| else p j (a j)) =
        ∏ j ∈ Finset.univ.erase i, p j (a j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [if_neg (Finset.mem_erase.mp hj).1]
    rw [hrest] at hq_prod
    simp only [hfactorrest, ↓reduceIte] at hfactor
    unfold jointLaw
    rw [← hp_prod, ← hq_prod, ← hfactor, ← mul_sub, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun j _ => (hp j).1 (a j))]
  have hsum : (∑ a, |jointLaw p a - jointLaw q a|) = ∑ b, |p i b - q i b| := by
    simp_rw [hpoint]
    rw [← Fintype.prod_sum (fun j b => if j = i then |p j b - q j b| else p j b)]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp only [if_neg hji, (hp j).2]
    · simp
  unfold tv
  rw [hsum]

/-- The hybrid argument for any finite dependent family of action sets. -/
theorem tv_jointLaw_le_sum {p q : ∀ i, B i → ℝ}
    (hp : ∀ i, IsProbability (p i)) (hq : ∀ i, IsProbability (q i)) :
    tv (jointLaw p) (jointLaw q) ≤ ∑ i, tv (p i) (q i) := by
  let hybrid (s : Finset I) : ∀ i, B i → ℝ := fun i => if i ∈ s then p i else q i
  have hprob (s : Finset I) (j : I) : IsProbability (hybrid s j) := by
    dsimp [hybrid]
    split_ifs <;> first | exact hp j | exact hq j
  have hbound (s : Finset I) : tv (jointLaw (hybrid s)) (jointLaw q) ≤
      ∑ i ∈ s, tv (p i) (q i) := by
    induction s using Finset.induction_on with
    | empty => simp [hybrid, tv_self]
    | @insert i s hi ih =>
        have hsingle : tv (jointLaw (hybrid (insert i s))) (jointLaw (hybrid s)) =
            tv (p i) (q i) := by
          rw [jointLaw_tv_eq_single i (hprob (insert i s))]
          · simp [hybrid, hi]
          · intro j hji
            simp [hybrid, Finset.mem_insert, hji]
        have htri := tv_triangle (jointLaw (hybrid (insert i s)))
          (jointLaw (hybrid s)) (jointLaw q)
        rw [hsingle] at htri
        rw [Finset.sum_insert hi]
        linarith
  simpa only [hybrid, Finset.mem_univ, if_true] using hbound Finset.univ

/-- Products are formed for a fixed common path, then that path is mixed.
This preserves dependence induced by the shared path. -/
theorem tv_sharedPath_jointLaw_le {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (p q : Ω → ∀ i, B i → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hp : ∀ ω i, IsProbability (p ω i)) (hq : ∀ ω i, IsProbability (q ω i)) :
    tv (actionMeasure w (fun ω => jointLaw (p ω)))
      (actionMeasure w (fun ω => jointLaw (q ω))) ≤
        ∑ ω, w ω * ∑ i, tv (p ω i) (q ω i) := by
  apply (tv_actionMeasure_le w _ _ hw).trans
  exact Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (tv_jointLaw_le_sum (hp ω) (hq ω)) (hw ω)

variable {Ω : Type*} [Fintype Ω] {Dates : I → Type*} [∀ i, Fintype (Dates i)]

/-- Full action law with independent dates conditional on the shared path.
The common path is averaged outside the entire product. -/
def sharedPathDateLaw (w : Ω → ℝ) (dateWeight : ∀ i, Dates i → ℝ)
    (s : ∀ i, Dates i → Ω → B i → ℝ) : (∀ i, B i) → ℝ :=
  actionMeasure w (fun ω => jointLaw
    (fun i => actionMeasure (dateWeight i) (fun k => s i k ω)))

/-- The averaged-control formula equals the full joint sampling formula,
including all common paths and all independently sampled player dates. -/
theorem sharedPathDateLaw_eq_full_date_sampling (w : Ω → ℝ)
    (dateWeight : ∀ i, Dates i → ℝ) (s : ∀ i, Dates i → Ω → B i → ℝ)
    (a : ∀ i, B i) :
    sharedPathDateLaw w dateWeight s a =
      ∑ ω, w ω * ∑ k : ∀ i, Dates i, ∏ i, dateWeight i (k i) * s i (k i) ω (a i) := by
  unfold sharedPathDateLaw actionMeasure jointLaw
  apply Finset.sum_congr rfl
  intro ω _
  exact congrArg (fun z => w ω * z)
    (Fintype.prod_sum (fun i k => dateWeight i k * s i k ω (a i)))

theorem sharedPathDateLaw_isProbability {w : Ω → ℝ}
    {dateWeight : ∀ i, Dates i → ℝ} {s : ∀ i, Dates i → Ω → B i → ℝ}
    (hw : IsProbability w) (hdate : ∀ i, IsProbability (dateWeight i))
    (hs : ∀ i k ω, IsProbability (s i k ω)) : IsProbability (sharedPathDateLaw w dateWeight s) := by
  apply actionMeasure_isProbability hw
  intro ω
  exact jointLaw_isProbability fun i => actionMeasure_isProbability (hdate i) (fun k => hs i k ω)

/-- General weighted date/path TV estimate, for every finite number of
players and dependent action/date sets. -/
theorem sharedPathDateLaw_tv_le {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {dateWeight : ∀ i, Dates i → ℝ} (hdate : ∀ i, IsProbability (dateWeight i))
    (s t : ∀ i, Dates i → Ω → B i → ℝ)
    (hs : ∀ i k ω, IsProbability (s i k ω)) (ht : ∀ i k ω, IsProbability (t i k ω)) :
    tv (sharedPathDateLaw w dateWeight s) (sharedPathDateLaw w dateWeight t) ≤
      ∑ ω, w ω * ∑ i, ∑ k, dateWeight i k * tv (s i k ω) (t i k ω) := by
  apply (tv_sharedPath_jointLaw_le w _ _ hw
    (fun ω i => actionMeasure_isProbability (hdate i) (fun k => hs i k ω))
    (fun ω i => actionMeasure_isProbability (hdate i) (fun k => ht i k ω))).trans
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (hw ω)
  exact Finset.sum_le_sum fun i _ => tv_actionMeasure_le (dateWeight i)
    (fun k => s i k ω) (fun k => t i k ω) (hdate i).1

/-- Coordinate control bounds on every path and date give an explicit
full-law TV radius. The source's norm-equivalence constant is replaced by
the fully computed block constant card(B_i)/2. -/
theorem sharedPathDateLaw_tv_le_of_coordinate_bound
    {w : Ω → ℝ} (hw : IsProbability w)
    {dateWeight : ∀ i, Dates i → ℝ} (hdate : ∀ i, IsProbability (dateWeight i))
    (s t : ∀ i, Dates i → Ω → B i → ℝ)
    (hs : ∀ i k ω, IsProbability (s i k ω)) (ht : ∀ i k ω, IsProbability (t i k ω))
    (r : I → ℝ) (hclose : ∀ i k ω a, |s i k ω a - t i k ω a| ≤ r i) :
    tv (sharedPathDateLaw w dateWeight s) (sharedPathDateLaw w dateWeight t) ≤
      ∑ i, (Fintype.card (B i) : ℝ) * r i / 2 := by
  apply tv_actionMeasure_le_uniform hw
  intro ω
  apply (tv_jointLaw_le_sum
    (fun i => actionMeasure_isProbability (hdate i) (fun k => hs i k ω))
    (fun i => actionMeasure_isProbability (hdate i) (fun k => ht i k ω))).trans
  apply Finset.sum_le_sum
  intro i _
  apply tv_actionMeasure_le_uniform (hdate i)
  intro k
  exact tv_le_of_coordinate_bound _ _ (hclose i k ω)

/-- A bound uniform over *every* candidate control profile gives a supremum
bound for the full set of action laws. The canonical profile is fixed first;
all path/date/coordinate closeness assumptions are explicit inputs. -/
theorem sharedPathDateLaw_candidate_diameter_conditional
    {Candidate : Type*} [Nonempty Candidate]
    {w : Ω → ℝ} (hw : IsProbability w)
    {dateWeight : ∀ i, Dates i → ℝ} (hdate : ∀ i, IsProbability (dateWeight i))
    (s : Candidate → ∀ i, Dates i → Ω → B i → ℝ)
    (canonical : ∀ i, Dates i → Ω → B i → ℝ)
    (hs : ∀ e i k ω, IsProbability (s e i k ω))
    (hcanonical : ∀ i k ω, IsProbability (canonical i k ω))
    (r : I → ℝ)
    (hclose : ∀ e i k ω a, |s e i k ω a - canonical i k ω a| ≤ r i) :
    sSup (Set.range fun pair : Candidate × Candidate =>
      tv (sharedPathDateLaw w dateWeight (s pair.1))
        (sharedPathDateLaw w dateWeight (s pair.2))) ≤
      ∑ i, (Fintype.card (B i) : ℝ) * r i := by
  have hradius (e : Candidate) :
      tv (sharedPathDateLaw w dateWeight (s e)) (sharedPathDateLaw w dateWeight canonical) ≤
        (∑ i, (Fintype.card (B i) : ℝ) * r i) / 2 := by
    simpa only [Finset.sum_div] using
      sharedPathDateLaw_tv_le_of_coordinate_bound hw hdate (s e) canonical
        (hs e) hcanonical r (hclose e)
  apply csSup_le (Set.range_nonempty _)
  rintro d ⟨⟨e, e'⟩, rfl⟩
  have htri := tv_triangle (sharedPathDateLaw w dateWeight (s e))
    (sharedPathDateLaw w dateWeight canonical) (sharedPathDateLaw w dateWeight (s e'))
  rw [tv_symm (sharedPathDateLaw w dateWeight canonical)
    (sharedPathDateLaw w dateWeight (s e'))] at htri
  linarith [hradius e, hradius e']

/-- Direct version for Euclidean block control errors, as used in the
finite-noise comparison. No unproved equivalence-of-norms step remains. -/
theorem sharedPathDateLaw_diameter_of_euclidean_control_bound
    {Candidate : Type*} [Nonempty Candidate]
    {w : Ω → ℝ} (hw : IsProbability w)
    {dateWeight : ∀ i, Dates i → ℝ} (hdate : ∀ i, IsProbability (dateWeight i))
    (s : Candidate → ∀ i, Dates i → Ω → B i → ℝ)
    (canonical : ∀ i, Dates i → Ω → B i → ℝ)
    (hs : ∀ e i k ω, IsProbability (s e i k ω))
    (hcanonical : ∀ i k ω, IsProbability (canonical i k ω))
    (r : I → ℝ)
    (hclose : ∀ e i k ω,
      ‖(WithLp.toLp 2 (s e i k ω - canonical i k ω) : EuclideanSpace ℝ (B i))‖ ≤ r i) :
    sSup (Set.range fun pair : Candidate × Candidate =>
      tv (sharedPathDateLaw w dateWeight (s pair.1))
        (sharedPathDateLaw w dateWeight (s pair.2))) ≤
      ∑ i, (Fintype.card (B i) : ℝ) * r i := by
  apply sharedPathDateLaw_candidate_diameter_conditional hw hdate s canonical hs hcanonical r
  intro e i k ω a
  exact (coordinate_abs_le_euclidean_norm _ _ a).trans (hclose e i k ω)

/-- The source's N^(-β/2) rate follows from a control bound with that rate;
the PDE comparison supplying this hypothesis is deliberately separate. -/
theorem sharedPathDateLaw_diameter_rate_conditional
    {Candidate : Type*} [Nonempty Candidate]
    {w : Ω → ℝ} (hw : IsProbability w)
    {dateWeight : ∀ i, Dates i → ℝ} (hdate : ∀ i, IsProbability (dateWeight i))
    (s : Candidate → ∀ i, Dates i → Ω → B i → ℝ)
    (canonical : ∀ i, Dates i → Ω → B i → ℝ)
    (hs : ∀ e i k ω, IsProbability (s e i k ω))
    (hcanonical : ∀ i k ω, IsProbability (canonical i k ω))
    (N : ℕ) (C β : ℝ)
    (hclose : ∀ e i k ω a,
      |s e i k ω a - canonical i k ω a| ≤ C * (N : ℝ) ^ (-β / 2)) :
    sSup (Set.range fun pair : Candidate × Candidate =>
      tv (sharedPathDateLaw w dateWeight (s pair.1))
        (sharedPathDateLaw w dateWeight (s pair.2))) ≤
      ((∑ i, (Fintype.card (B i) : ℝ)) * C) * (N : ℝ) ^ (-β / 2) := by
  have h := sharedPathDateLaw_candidate_diameter_conditional hw hdate s canonical
    hs hcanonical (fun _ => C * (N : ℝ) ^ (-β / 2)) hclose
  simpa only [← Finset.sum_mul, ← mul_assoc] using h

end Product

section ModelBridge

variable {I : Type} {B : I → Type} [Fintype I] [∀ i, Fintype (B i)]

local instance productTVModelDecidableEq : DecidableEq I := Classical.decEq I

/-- The product estimate applies directly to the Model's probability type. -/
theorem independentAction_tv_le (p q : ∀ i, DiscreteProb (B i)) :
    tv (independentAction I B p).mass (independentAction I B q).mass ≤
      ∑ i, tv (p i).mass (q i).mass := by
  classical
  exact tv_jointLaw_le_sum (fun i => ⟨(p i).nonneg, (p i).finite_total⟩)
    (fun i => ⟨(q i).nonneg, (q i).finite_total⟩)

end ModelBridge

end KM
