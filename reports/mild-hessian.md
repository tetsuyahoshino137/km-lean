# Actual Duhamel Hessian and spatial regularity

Reference: the read-only `260908main5.tex`, lines 1625–1638, especially the
twice differentiated mild integral and its integrable bounds in line 1638.
The time-regularity step beginning at line 1640 is not claimed here.

New files: `KM/MildHessianKernel.lean`, `KM/MildHessian.lean`,
`KM/MildHessianRegularity.lean`, `KM/MildHessianBCF.lean`.

The forcing is an actual path `F : ℝ → (Space d →ᵇ Space d)`, continuous in
the bounded-function norm, with a common finite bound `‖F(s)‖ ≤ M` and a
common global spatial Hölder bound
`‖F(s,x)−F(s,y)‖ ≤ H ‖x−y‖^α`. Here `H ≥ 0`, `0 < α ≤ 1`, and diffusion
`ν > 0`. For Hessian Hölder continuity one chooses `0 ≤ β < α`; uniform
continuity and C² use `β > 0`. The existing actual Duhamel constructor also
carries each forcing's uniform-continuity proof; for positive α this is a
consequence of the stated global Hölder bound. There is no forcing-time
Hölder assumption. The dimension d is arbitrary, including zero.

The integration variable is the lag `r=t−s`. The defined
`duhamelHessianKernel` is the actual Fréchet derivative of
`(duhamelKernel ... t r).val.2`. At every positive lag its gradient and Hessian
are identified with the actual first and second Fréchet derivatives of the
actual Gaussian convolution with covariance `ν²r I`. No derivative field is
introduced in place of a differentiation proof.

Lag measurability is proved from existing continuity of the C1-valued
Duhamel kernel on `(0,∞)`. Continuous evaluation gives joint continuity of
its gradient in lag and space. Mathlib's parameterized-derivative
measurability theorem then makes the Hessian measurable in lag. Its target
is a finite-dimensional operator space, so this gives strong measurability;
restriction to `(0,t]` is explicit. No measurability premise is added.

The actual heat estimate gives, for every space point and every positive
lag,

\[
\|D^2P_rF(t-r)(x)\|\le A_{d,\nu,\alpha}H\,r^{-1+\alpha/2}.
\]

The real power is interval-integrable because α is positive. This proves
Hessian-kernel Bochner integrability up to the singular endpoint. The same
bound holds on every spatial neighborhood with one common radius (the proof
chooses radius 1); thus the dominated differentiation theorem applies with
all its hypotheses discharged. The existing C1 integral, followed by
continuous linear gradient evaluation, is exactly the integral being
differentiated. Consequently `duhamel_gradient_hasFDerivAt` and
`duhamel_hessian_eq_integral` prove the actual second derivative identity.

The resulting estimates retain their near-zero factors:

\[
\|D^2\mathcal D_F(t)(x)\|
\le A_{d,\nu,\alpha}H\frac{2t^{\alpha/2}}{\alpha},
\]
\[
\|D^2\mathcal D_F(t)(x)-D^2\mathcal D_F(t)(y)\|
\le B_{d,\nu,\alpha,\beta}H
\frac{2t^{(\alpha-\beta)/2}}{\alpha-\beta}\|x-y\|^\beta.
\]

The constants are explicit: A is `secondHolderConstant d α × ν^(α−2)`;
B is `hessianHolderConstant d α β × ν^(α−β−2)`. The integrated bounds hold
for all `t ≥ 0`; separate uniform versions replace the time powers by 1 only
when `t ≤ 1`. Thus the estimates also retain the small-interval information
needed after restarting a mild solution.

Positive β yields global uniform continuity of the Hessian. Its actual
bounded-continuous package is `duhamelHessianBCF`, with a norm estimate
retaining `t^(α/2)`. `duhamelHessianBCF_eq_actual` identifies this package
with `fderiv ℝ (fderiv ℝ (duhamel ...).val.1)`, and
`duhamel_contDiff_two` proves actual C² regularity of the value function.

This closes the general-forcing Duhamel spatial step. Substituting the actual
nonlinear forcing, adding the initial heat Hessian, and deriving regularity
in time are separate interfaces owned by the parent modules. In particular,
this report does not assert a complete classical PDE construction. Compared
with the manuscript, the proof directly uses dominated differentiation with
an integrable common bound; explicit truncation and a subsequent limit are
unnecessary. This is an equivalent proof of the omitted analytic detail,
not a change to the mathematical claim.

Validation artifacts: `logs/mild-hessian-bcf-build1.log`,
`scripts/mild_hessian_audit.lean`, and `logs/mild-hessian-axioms.log`.
The four-module build and audit both exited 0. All 26 theorems/lemmas have
recursive axiom lists contained in `propext`, `Classical.choice`, and
`Quot.sound`; there are no additional axioms or unfinished proofs.
