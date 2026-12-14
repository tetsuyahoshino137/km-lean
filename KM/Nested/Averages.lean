import KM.Nested.ForecastTargets

/-! Finite uniform averages, exchange of coordinates and linearity of the list draw. -/

noncomputable section
namespace KM.Nested
open Classical

section
variable {D U : Type} [Fintype D] [Fintype U]

theorem avg_nonneg {f : D → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem avg_mono {f g : D → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem avg_const [Nonempty D] (a : ℝ) : avg (fun _ : D => a) = a := by
  have hc : (Fintype.card D : ℝ) ≠ 0 := by positivity
  simp [avg, mul_div_cancel_left₀, hc]

theorem avg_add (f g : D → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg, Finset.sum_add_distrib, add_div]; rfl

theorem avg_const_mul (a : ℝ) (f : D → ℝ) :
    avg (fun x => a * f x) = a * avg f := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc]; rfl

theorem avg_mul_const (f : D → ℝ) (a : ℝ) :
    avg (fun x => f x * a) = avg f * a := by
  rw [avg, ← Finset.sum_mul, mul_div_right_comm]; rfl

theorem avg_sum (f : U → D → ℝ) : avg (fun x => ∑ a, f a x) = ∑ a, avg (f a) := by
  simp only [avg, Finset.sum_comm (s := Finset.univ (α := D)) (t := Finset.univ (α := U)),
    Finset.sum_div]

theorem avg_comm (f : D → U → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

theorem avg_pair (f : D × U → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.sum_div]
  rw [mul_comm, div_mul_eq_div_div]

theorem avg_equiv (e : D ≃ U) (f : U → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg, avg, e.sum_comp f, Fintype.card_congr e]

variable [DecidableEq D] [Nonempty U]

/-- Exchange a fresh draw and a selected coordinate; this is an involution. -/
theorem avg_resample (i : D) (f : (D → U) → ℝ) :
    avg f = avg (fun u => avg (fun w => f (Function.update w i u))) := by
  let swap : U × (D → U) → U × (D → U) := fun p => (p.2 i, Function.update p.2 i p.1)
  have hs : Function.Involutive swap := by
    rintro ⟨u,w⟩
    simp [swap]
  have he := avg_equiv (Function.Involutive.toPerm swap hs) (fun p => f p.2)
  rw [avg_pair, avg_pair (fun p : U × (D → U) => f p.2)] at he
  change avg (fun u => avg (fun w => f (Function.update w i u))) =
    avg (fun _ : U => avg f) at he
  rw [avg_const] at he
  exact he.symm

theorem avg_eval (i : D) (f : U → ℝ) : avg (fun w : D → U => f (w i)) = avg f := by
  rw [avg_resample i]
  simp only [Function.update_self, avg_const]

end

variable {I : Type} {A : I → Type} {N J : ℕ}
variable [Fintype I] [∀ i, Fintype (A i)]

theorem draw_mono {f g : (I → Word A N J) → ℝ} (h : ∀ x, f x ≤ g x) : draw f ≤ draw g :=
  avg_mono fun _ => avg_mono fun _ => avg_mono fun _ => h _

theorem draw_nonneg {f : (I → Word A N J) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ draw f :=
  avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => h _

theorem draw_add (f g : (I → Word A N J) → ℝ) :
    draw (fun x => f x + g x) = draw f + draw g := by
  simp only [draw, avg_add]

theorem draw_const_mul (a : ℝ) (f : (I → Word A N J) → ℝ) :
    draw (fun x => a * f x) = a * draw f := by
  simp only [draw, avg_const_mul]

theorem draw_mul_const (f : (I → Word A N J) → ℝ) (a : ℝ) :
    draw (fun x => f x * a) = draw f * a := by
  simp only [draw, avg_mul_const]

theorem draw_sum {D : Type} [Fintype D] (f : D → (I → Word A N J) → ℝ) :
    draw (fun x => ∑ a, f a x) = ∑ a, draw (f a) := by
  simp only [draw, avg_sum]

theorem draw_const [NeZero N] [NeZero J] : DrawConstStatement A N J := by
  intro a
  simp only [draw, avg_const]

end KM.Nested
