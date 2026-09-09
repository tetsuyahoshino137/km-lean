import KM.Regularization

/-! Limit passage in finite realization, TeX lines 1494–1503.
This proves the support argument once convergence of the implemented payoff
numerators has been established. It does not assume or prove the actuators. -/
namespace KM
open Filter Topology

theorem support_max_preserved_in_limit {A : Type*}
    (x u : ℕ → A → ℝ) (xstar ustar : A → ℝ)
    (hx : ∀ a, Tendsto (fun l => x l a) atTop (𝓝 (xstar a)))
    (hu : ∀ a, Tendsto (fun l => u l a) atTop (𝓝 (ustar a)))
    (hbr : ∀ l a, 0 < x l a → ∀ b, u l b ≤ u l a) :
    ∀ a, 0 < xstar a → ∀ b, ustar b ≤ ustar a := by
  intro a ha b
  have hpos : ∀ᶠ l in atTop, 0 < x l a := (hx a).eventually (Ioi_mem_nhds ha)
  have hineq : ∀ᶠ l in atTop, u l b ≤ u l a :=
    hpos.mono (fun l hl => hbr l a hl b)
  exact le_of_tendsto_of_tendsto (hu b) (hu a) hineq

/-- The limit vector may differ from the target evaluation by a positive
scale and an action-independent constant; all ties are preserved. -/
theorem support_max_positive_affine {A : Type*} (x w : A → ℝ)
    {c d : ℝ} (hc : 0 < c) :
    (∀ a, 0 < x a → ∀ b, c*w b+d ≤ c*w a+d) ↔
      (∀ a, 0 < x a → ∀ b, w b ≤ w a) := by
  simp only [add_le_add_iff_right, mul_le_mul_iff_right₀ hc]

#print axioms support_max_preserved_in_limit
end KM
