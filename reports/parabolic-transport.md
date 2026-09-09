# Coordinate transport, time reversal, and actual feedback concentration

Reference: read-only `260908main5.tex`, lines 405–423 (feedback/PDE drift),
693–700 and 737–747 (all-equilibrium law concentration), 780–787 (fix the
analytic parameters before choosing N), and 1570–1642 (forward mild/classical
construction and time reversal).

`KM/ParabolicTransport.lean` constructs isometric transport of continuous
linear maps and bilinear maps. For isometries `e : E ≃ₗᵢ E′`,
`q : G ≃ₗᵢ G′`, and `p(x)=q⁻¹(f(e x))`, the actual derivatives satisfy

\[
Dp(x)h=q^{-1}(Df(ex)(eh)),\qquad
D^2p(x)(h,k)=q^{-1}(D^2f(ex)(eh,ek)).
\]

The operator norm and the norm of differences are preserved exactly;
there is no dimension-dependent loss from the reindexing. These identities
also respect Mathlib's zero convention outside differentiability points.
The actual Mathlib Laplacian transforms as
`Δp(x)=q⁻¹(Δf(ex))`. Its proof computes the trace in an orthonormal basis and
its image under e. No substituted Laplacian or unproved covariance field is
used. In particular, this applies to the actual `payoffCoordinates` isometry
between player/action coordinates and `Fin (card (Σ i, Aᵢ))`.

`KM/ParabolicTimeReversal.lean` defines

\[
v(t,x)=e^{-1}(u(1-t,ex)),\qquad
v_t(t,x)=-e^{-1}(u_t(1-t,ex)).
\]

It proves the within-derivative chain rule on the entire closed interval
`[0,1]`, including both endpoints. The reflection preserves this interval
and the absolute time distance. Gradient bounds, Hessian bounds, spatial
Hölder bounds, and time Hölder bounds are therefore transported with the
same constants. If the forward drift is `e f e⁻¹`, the actual forward PDE
`u_t=Du[(e f e⁻¹)(u)]+(ν²/2)Δu` becomes exactly
`v_t+Dv[f(v)]+(ν²/2)Δv=0`. The terminal condition is the transported forward
initial condition. No N is involved in this construction.

`KM/ParabolicFeedback.lean` contains explicitly conditional intermediate
interfaces. They enumerate the actual forward C² condition, derivative
bounds, spatial/time Hölder conditions, within-time derivative, initial
condition, and forward PDE in their types. The proofs discharge every
coordinate/time-reversal step and then apply the previously proved actual
feedback-law asymptotics and finite-size selection. These intermediate
statements themselves do not establish forward PDE existence.

`KM/ParabolicActualData.lean` extracts total-time value and time-derivative
functions from the actual C1 path produced by classical existence. The
endpoint extension is proved to agree with the original path on `[0,1]`.
The stored gradient is identified with the actual Fréchet derivative, and
`GlobalParabolicBounds` is expanded into each raw condition required by the
intermediate interface. The candidate time vector is separately identified
both with the actual within-time derivative and with the actual Laplacian
plus nonlinear term.

The final `KM/ParabolicActualFeedback.lean` interface takes a fixed actual
smooth compact cutoff V, positive ν and η, finite players, and finite
nonempty action sets. It constructs the isometrically transported actual
bounded Lipschitz feedback drift and the actual initial C1 datum, and invokes
`exists_global_classical_mildSolution`. Consequently no PDE solution,
regularity certificate, rate, or diameter bound is a premise of
`smooth_payoff_feedback_concentration`.

This theorem uses one constructed solution, choosing the permitted Hölder
exponent 1/2 to obtain a common nonnegative constant C. It returns one fixed
backward map v, before quantifying over all N or requested tolerances, with
terminal value V and

- the actual all-feedback-equilibrium canonical TV radius tending to zero;
- the actual all-feedback-equilibrium pair diameter tending to zero;
- for every positive ρ and every lower bound Nmin, a positive N≥Nmin with
  the verified small-step inequality, actual canonical-law probability,
  nonempty actual feedback candidates, strict radius supremum `<ρ/8`, the
  corresponding individual all-equilibrium bounds, and pair diameter `<ρ`.

The scalar C is an analytic comparison constant. It is unrelated to the
bad-type probability bound `n L ν sqrt(d)/s`, whose parameters and purpose
are separate. Finite elaboration realization, normality/decomposition, and
the limiting actual-BNE-to-feedback property are not proved by this module.
Thus this closes the PDE input to feedback concentration for the manuscript's
constructed smooth compact cutoff class, not the entire implementation or
the final KM theorem.

Validation artifacts: `logs/parabolic-transport-build2.log`,
`logs/parabolic-time-reversal-build1.log`, `logs/parabolic-feedback-build2.log`,
`logs/parabolic-actual-data-build1.log`, `scripts/parabolic_transport_audit.lean`,
and `logs/parabolic-transport-axioms.log`. The final actual-feedback build log
is recorded with the completed audit below.

最終実行記録: `logs/parabolic-actual-feedback-build3.log` は exit 0。`scripts/parabolic_transport_audit.lean` による全 34 定理の再帰的公理監査 (`logs/parabolic-transport-axioms.log`) は exit 0、使用公理はすべて `propext`, `Classical.choice`, `Quot.sound` のみ。PDE・正則性・収束評価を公理や未証明フィールドへ置き換えていない。
