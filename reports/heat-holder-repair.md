# Actual heat Hölder estimates: elaboration repair and verification

Reference: read-only `260908main5.tex`, lines 1616–1624 (heat gradient Hölder
and derivative scaling), 1633–1638 (interpolation of orders 2 and 3).

`KM/HeatHolderEstimates.lean` now builds without changing any mathematical
definition, hypothesis, estimate, or constant. The original single application
of `function_holder_of_scaled_derivative_bounds` to the operator-valued Hessian
exhausted 5,000,000 heartbeats in weak-head normalization. Diagnostic staging
showed that Hessian differentiability and both derivative bounds had already
elaborated; the expensive part was the interpolation application.

The repair specializes the general interpolation theorem to the source and
bilinear target types first, then supplies the actual Hessian and its
differentiability, the scalar parameters, and finally the two bounds. With
this separation, the complete file builds with a 500,000-heartbeat limit.
This is an implementation obstacle, not a mathematical correction or a new
assumption. `KM/HeatTimePowers.lean` required no source changes.

For positive variance `v`, bounded uniformly continuous input `φ`,
`0 ≤ α,β ≤ 1`, and an explicitly given global Hölder bound `H ≥ 0`, the actual
second Fréchet derivative of the actual Gaussian convolution satisfies

\[
\|D^2P_v\varphi(x)-D^2P_v\varphi(y)\|
\le (C_{d,\alpha,\beta}H)
v^{-1+(\alpha-\beta)/2}\|x-y\|^\beta.
\]

The proof derives differentiability from `heat_third_hasFDerivAt`, uses the
already proved actual second and third derivative bounds, and applies the
proved norm interpolation theorem. The input constant `H` remains linear.
Substituting `v = ν²t` gives the exact factor
`ν^(α−β−2) t^(−1+(α−β)/2)`. The analogous first-gradient bound has factor
`ν^(−(1+α)) t^(−(1+α)/2) ‖φ‖`.

`positiveTimeHeatC1_derivative_holder` identifies the derivative component of
the actual C1 heat object with the actual Fréchet derivative, then applies
this bound. These estimates themselves do not assume a PDE solution, a
Duhamel differentiation theorem, or the desired regularity as an input.
They also do not by themselves assert the later differentiation of the
Duhamel integral in manuscript line 1638. The derivative estimates used here
are orders 1–3; this repair does not claim the manuscript's all-orders
`j ≥ 1` statement has been newly proved.

Validation: `logs/heat-holder-time-repair-build1.log` records a successful
build of both modules (HeatHolderEstimates 7.1 seconds, HeatTimePowers 6.4
seconds). `scripts/heat_holder_time_audit.lean` and
`logs/heat-holder-time-axioms.log` audit all 11 theorems/lemmas in the two
files: every recursive axiom list is a subset of `propext`,
`Classical.choice`, and `Quot.sound`. No new axiom or unfinished proof was
introduced.
