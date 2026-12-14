# Proof map for Theorem 1

This guide follows §2 of *Outcome determinacy with nested groups*. Line numbers refer to the TeX version identified by SHA-256 `2feb0580137023ac50e721dc748c1b2a259a017dc00af2d660149e9215b58c5b`. The statement and model are at lines 149–162. The seven sections below trace the reasoning from the finite draw to the strict supremum bound.

Read [Main.lean](../KM/Nested/Main.lean) for the overall argument. [Core.lean](../KM/Nested/Core.lean) defines the list draw, forecasts and accumulated vectors. The tables pair every frozen proposition with its proof. Of the 57 entries in [the route file](../checks/route.tsv), only the cardinality identity is supplementary. The [audit](../Audit.lean) traces local declaration values from `KM.Nested.mainTheoremStatement_proved` to the other 56 proofs and checks selected dependencies between them.

## A. Forecasts and the hidden length

**Lines 166–175.** Write $n$ for the number of players and $d$ for the number of action profiles. A card has one grid index per action profile, giving a deck of size $H=J^d$. A word is a list of $N$ cards. At depth $k$, the first $k$ slots of a word represent a prefix. The operation `KM.Nested.splice` keeps those slots and fills the rest from another word. The equivalence in [Forecast.lean](../KM/Nested/Forecast.lean) removes the redundant coordinates from a completion average.

The functional `KM.Nested.draw` averages a test function over $K$, a shared word and independent private words. Each player sees only her spliced list. Coincidences after the shared prefix are allowed. The list weight is $z=H^{-N}$ at every $K$, so the conditional law of $K$ stays uniform. [Draw.lean](../KM/Nested/Draw.lean) also computes the Bayes ratio in `KM.Nested.drawK_posterior`. The proof of incentives uses the equivalent weighted sums.

Let $Q_i(s)$ average player $i$’s mixed action over uniform completions of $s$. For the joint law at that prefix, independent completions give $P_s=\bigotimes_i Q_i(s)$. Fixing the entire list of player $i$ leaves the opponents’ marginal of that product unchanged. The two formulas for opponents’ actions below accept any real test function on the **joint** opponents’ action space. The payoff calculation in C uses a particular test. The distribution calculation in F averages the products themselves.

| Mathematical step | Frozen proposition | Proof |
|---|---|---|
| Deck size $H=J^d$ and word count $H^N$ (supplement) | [`KM.Nested.DeckStatement`](../KM/Nested/ForecastTargets.lean#L36) | [`KM.Nested.deck_size`](../KM/Nested/Forecast.lean#L18) |
| Completion by a fresh suffix | [`KM.Nested.SuffixStatement`](../KM/Nested/ForecastTargets.lean#L40) | [`KM.Nested.suffix_eq`](../KM/Nested/Forecast.lean#L40) |
| Each forecast is a probability law | [`KM.Nested.QProbStatement`](../KM/Nested/ForecastTargets.lean#L44) | [`KM.Nested.Q_prob`](../KM/Nested/Forecast.lean#L51) |
| Terminal forecast equals the list strategy | [`KM.Nested.QTerminalStatement`](../KM/Nested/ForecastTargets.lean#L47) | [`KM.Nested.Q_terminal`](../KM/Nested/Forecast.lean#L60) |
| Parent forecast is the mean of child forecasts | [`KM.Nested.QChildStatement`](../KM/Nested/ForecastTargets.lean#L50) | [`KM.Nested.Q_child`](../KM/Nested/Forecast.lean#L68) |
| The original draw preserves constants | [`KM.Nested.DrawConstStatement`](../KM/Nested/ForecastTargets.lean#L67) | [`KM.Nested.draw_const`](../KM/Nested/Averages.lean#L97) |
| A list is uniform at each fixed length | [`KM.Nested.MarginalKStatement`](../KM/Nested/ForecastTargets.lean#L70) | [`KM.Nested.drawK_marginal`](../KM/Nested/Draw.lean#L19) |
| A list is uniform after averaging lengths | [`KM.Nested.MarginalStatement`](../KM/Nested/ForecastTargets.lean#L73) | [`KM.Nested.draw_marginal`](../KM/Nested/Draw.lean#L36) |
| Weight $z$ of one specified list | [`KM.Nested.WeightStatement`](../KM/Nested/ForecastTargets.lean#L76) | [`KM.Nested.draw_weight`](../KM/Nested/Draw.lean#L41) |
| Product law at a fixed prefix | [`KM.Nested.ProductStatement`](../KM/Nested/ForecastTargets.lean#L89) | [`KM.Nested.draw_product`](../KM/Nested/Draw.lean#L62) |
| Opponents’ law at fixed $K$ and own list | [`KM.Nested.OpponentsKStatement`](../KM/Nested/ForecastTargets.lean#L79) | [`KM.Nested.drawK_opponents`](../KM/Nested/Draw.lean#L141) |
| Opponents’ law averaged over $K$ | [`KM.Nested.OpponentsStatement`](../KM/Nested/ForecastTargets.lean#L84) | [`KM.Nested.draw_opponents`](../KM/Nested/Draw.lean#L168) |

## B. Cards and one common prior

**Lines 177–185 and 230.** The midpoint grid on $[b-2n,b+2n]$ has step $h=4n/J$. The centered square is bounded by $4n^2$. For each cross term in the square of the centered list mean, resampling one of its two independent coordinates gives expectation zero. A pointwise indicator bound gives the Chebyshev estimate $4n^2/(Nb^2)$ per coordinate. A list is regular if every coordinate of its average $v(w)$ lies in $[0,2b]$.

| Mathematical step | Frozen proposition | Proof |
|---|---|---|
| Grid mean $b$ by reflection | [`KM.Nested.GridMeanStatement`](../KM/Nested/MomentTargets.lean#L8) | [`KM.Nested.gridMeanStatement_proved`](../KM/Nested/Grid.lean#L7) |
| One centered second moment | [`KM.Nested.GridVarianceStatement`](../KM/Nested/MomentTargets.lean#L11) | [`KM.Nested.gridVarianceStatement_proved`](../KM/Nested/Grid.lean#L24) |
| Variance bound for the list mean | [`KM.Nested.MomentStatement`](../KM/Nested/MomentTargets.lean#L17) | [`KM.Nested.momentStatement_proved`](../KM/Nested/Moment.lean#L40) |
| Probability of one coordinate leaving the interval | [`KM.Nested.ChebyshevStatement`](../KM/Nested/MomentTargets.lean#L21) | [`KM.Nested.chebyshevStatement_proved`](../KM/Nested/Moment.lean#L56) |

[PriorTargets.lean](../KM/Nested/PriorTargets.lean) specifies the raw labels, states, weights and payoffs. For each regular list $w$ of player $i$, `KM.Nested.meeting` assigns the other players the commitments $c_{-i}$. The term $zv(w)(c)$ enters the sum for every full profile $c$. Differences only in $c_i$ produce coincident states, and the raw distribution adds their weights. Regular types always receive $g_i$. Irregular lists receive no extra meetings and have payoff $g_i(a)+V_i(a_i,v(w))$.

The subtype `KM.Nested.Active` retains exactly the labels of positive raw marginal mass. The proof `KM.Nested.preserved_state` lifts each positive state to this space. Restricting the sum therefore preserves every expectation. The structure `KM.Nested.Experiment` specifies both the normalized weights and the payoff table used by `KM.Nested.Experiment.game`. The transfer identity on arbitrary tests is used for interim numerators in C and for normality and outcomes in G. A common payoff bound follows from finiteness. These steps also apply if some commitment labels have zero weight.

| Mathematical step | Frozen proposition | Proof |
|---|---|---|
| Aggregate all contributions to each raw state | [`KM.Nested.RawMassStatement`](../KM/Nested/PriorTargets.lean#L95) | [`KM.Nested.rawMass_eq`](../KM/Nested/PriorSupport.lean#L128) |
| Total unnormalized mass $1+R$ | [`KM.Nested.MassStatement`](../KM/Nested/PriorTargets.lean#L103) | [`KM.Nested.mass_eq`](../KM/Nested/Prior.lean#L12) |
| List marginal before normalization | [`KM.Nested.ListMarginalStatement`](../KM/Nested/PriorTargets.lean#L106) | [`KM.Nested.list_marginal`](../KM/Nested/Prior.lean#L16) |
| Preserve weighted sums on the supported labels | [`KM.Nested.RemovalStatement`](../KM/Nested/PriorTargets.lean#L99) | [`KM.Nested.removal`](../KM/Nested/PriorSupport.lean#L70) |
| Construct a finite elaboration with positive marginals | [`KM.Nested.FiniteExperimentStatement`](../KM/Nested/PriorTargets.lean#L110) | [`KM.Nested.finite_experiment`](../KM/Nested/Prior.lean#L27) |
| Transfer a test to the normalized prior | [`KM.Nested.TransferStatement`](../KM/Nested/PriorTargets.lean#L115) | [`KM.Nested.transfer`](../KM/Nested/PriorSupport.lean#L142) |
| Regular lists are normal in every supported state | [`KM.Nested.NormalStatement`](../KM/Nested/PriorTargets.lean#L119) | [`KM.Nested.normal`](../KM/Nested/PriorSupport.lean#L147) |
| Sum the added weights and obtain $R\le 2ndb$ | [`KM.Nested.MassBoundStatement`](../KM/Nested/ProofTargets.lean#L16) | [`KM.Nested.massBoundStatement_proved`](../KM/Nested/Parameters.lean#L10) |

## C. Incentives

**Lines 187–197.** Write $X$ for the manuscript’s $x$. For signed weights $y$, `KM.Nested.V` evaluates $\sum_c y(c)g_i(a_i,c_{-i})$. The accumulated vector satisfies

```math
X(\varnothing)=0,\qquad X(su)=X(s)+P_s+u,\qquad
X(w)/N=N^{-1}\sum_{k=0}^{N-1}P_{w^{\le k}}+v(w).
```

A commitment label pays one for its assigned action and zero otherwise. At equilibrium this forces a point mass. To evaluate sums on raw states, `KM.Nested.Experiment.extend` assigns that same point mass to discarded commitments. The extension agrees with the actual strategy on all surviving labels.

For a regular list, the added meetings contribute $zV_i(a_i,v(w))$ before normalization. For an irregular list the same term comes from the list-state payoff adjustment. [Incentives.lean](../KM/Nested/Incentives.lean) connects both contributions to `KM.Elaboration.interimNumerator` and divides by the actual marginal. The global factor $1/(1+R)$ and $z$ cancel. The interim payoff is $V_i(a_i,X(w)/N)/(1+\Lambda(w))$ for a regular list, where $\Lambda(w)=\sum_c v(w)(c)$. For an irregular list the denominator is one. Positivity of the denominator and $N$ gives `KM.Nested.Optimal` on the support of each list strategy.

| Mathematical step | Frozen proposition | Proof |
|---|---|---|
| Initial value at the root | [`KM.Nested.XZeroStatement`](../KM/Nested/ForecastTargets.lean#L55) | [`KM.Nested.X_zero`](../KM/Nested/Forecast.lean#L95) |
| Update with one product law and one card | [`KM.Nested.XChildStatement`](../KM/Nested/ForecastTargets.lean#L58) | [`KM.Nested.X_child`](../KM/Nested/Forecast.lean#L99) |
| Decompose the full-list vector divided by $N$ | [`KM.Nested.XFinalStatement`](../KM/Nested/ForecastTargets.lean#L63) | [`KM.Nested.X_final`](../KM/Nested/Forecast.lean#L120) |
| Commitment purity from BNE | [`KM.Nested.CommitStatement`](../KM/Nested/PriorTargets.lean#L122) | [`KM.Nested.commit`](../KM/Nested/Commitments.lean#L35) |
| List-state contribution to the numerator | [`KM.Nested.ListPayStatement`](../KM/Nested/PriorTargets.lean#L135) | [`KM.Nested.list_pay`](../KM/Nested/Incentives.lean#L44) |
| Added contribution to the numerator | [`KM.Nested.ExtraPayStatement`](../KM/Nested/PriorTargets.lean#L141) | [`KM.Nested.extra_pay`](../KM/Nested/Commitments.lean#L85) |
| Actual interim payoff including its denominator | [`KM.Nested.InterimStatement`](../KM/Nested/PriorTargets.lean#L146) | [`KM.Nested.interim`](../KM/Nested/Incentives.lean#L66) |
| Support optimality for the accumulated vector | [`KM.Nested.IncentivesStatement`](../KM/Nested/PriorTargets.lean#L152) | [`KM.Nested.incentives`](../KM/Nested/Incentives.lean#L74) |


## D. Pairing cards

**Lines 200–209 and 223.** For two possibly equal equilibria compare arbitrary prefixes $s,t$ at the same depth $k<N$. In [ComparisonTargets.lean](../KM/Nested/ComparisonTargets.lean), `KM.Nested.gap` is the maximum individual forecast distance $p$, `KM.Nested.radius` is $r=\lVert X(s)-X'(t)\rVert_1/(2n)$, and `KM.Nested.delta` is the difference after adding the respective product laws, before the next card.

[ProductTV.lean](../KM/ProductTV.lean) supplies the one-factor-at-a-time inequality and convexity under common weights. Translate each coordinate against the change by $\lfloor|\delta(c)|/h\rfloor$ grid steps. A permutation pairs the full decks. Its boundary contains the wrapped entries, or the entire coordinate grid if the shift is at least $J$. On the remaining cards the absolute residual is strictly less than $h$ per entry. A union bound gives

```math
\alpha\le\sum_c\frac{|\delta(c)|}{Jh}
\le\frac{2n(r+p)}{4n}=\frac{r+p}{2}.
```

Convexity uses the child average **for each individual forecast**. The permutation keeps the second average unchanged, and each boundary card costs at most one.

| Mathematical step | Frozen proposition | Proof |
|---|---|---|
| Product TV is at most the sum of individual TVs, hence at most $np$ | [`KM.Nested.ProductGapStatement`](../KM/Nested/ComparisonTargets.lean#L99) | [`KM.Nested.productGapStatement_proved`](../KM/Nested/Pairing.lean#L62) |
| Bound $\lVert\delta\rVert_1$ by $2n(r+p)$ | [`KM.Nested.DeltaStatement`](../KM/Nested/ComparisonTargets.lean#L104) | [`KM.Nested.deltaStatement_proved`](../KM/Nested/Pairing.lean#L69) |
| Signed integer shift and boundary size | [`KM.Nested.ShiftStatement`](../KM/Nested/ComparisonTargets.lean#L19) | [`KM.Nested.shiftStatement_proved`](../KM/Nested/GridMatch.lean#L34) |
| Full-deck permutation and strict residual | [`KM.Nested.GridMatchStatement`](../KM/Nested/ComparisonTargets.lean#L25) | [`KM.Nested.gridMatchStatement_proved`](../KM/Nested/GridMatch.lean#L97) |
| Apply the grid bound to the actual updates | [`KM.Nested.PairingStatement`](../KM/Nested/ComparisonTargets.lean#L114) | [`KM.Nested.pairingStatement_proved`](../KM/Nested/Pairing.lean#L91) |
| Bound the parent TV by mean paired child TV | [`KM.Nested.ConvexStatement`](../KM/Nested/ComparisonTargets.lean#L108) | [`KM.Nested.convexStatement_proved`](../KM/Nested/Pairing.lean#L23) |
| Matched child radius at most $2d/J$ | [`KM.Nested.NewRStatement`](../KM/Nested/ComparisonTargets.lean#L121) | [`KM.Nested.newRStatement_proved`](../KM/Nested/Pairing.lean#L35) |

## E. Near ties on the last card

**Lines 211–220.** At depth $N-1$, unequal mixed actions allow a choice of distinct actions, one in each support. This covers different mixing probabilities on identical supports. The argument in [Comparison.lean](../KM/Nested/Comparison.lean) applies C twice to get opposite weak signs for the payoff-row difference $\Delta$ on the paired vectors. D then implies $|\Delta\cdot X(su)|\le dMh$, where $M=\max_c|\Delta(c)|$.

Nonexceptionality gives $M>0$. Hold the other entries fixed and vary a coordinate attaining $M$. The affine function has absolute slope $Mh$ per step. At most $2d+1$ indices can lie in the indicated interval, regardless of slope sign. The count covers **all** first-side cards satisfying the inequality. Reversing the pair negates the expression and preserves its absolute value. Sum over two-element subsets within each player’s action set, then take the maximum over players. Writing $C=\max_i\binom{|A_i|}{2}$ gives $p\le(r+p)/2+(2d+1)C/J$.

| Mathematical step | Frozen proposition | Proof |
|---|---|---|
| Distinct supported actions across unequal distributions | [`KM.Nested.SupportStatement`](../KM/Nested/ComparisonTargets.lean#L58) | [`KM.Nested.supportStatement_proved`](../KM/Nested/NearTies.lean#L86) |
| Opposite signs imply the near-tie inequality | [`KM.Nested.TieStatement`](../KM/Nested/ComparisonTargets.lean#L62) | [`KM.Nested.tieStatement_proved`](../KM/Nested/NearTies.lean#L97) |
| At most $2d+1$ grid indices in one slice | [`KM.Nested.SliceStatement`](../KM/Nested/ComparisonTargets.lean#L33) | [`KM.Nested.sliceStatement_proved`](../KM/Nested/NearTies.lean#L16) |
| Lift the slice count to the entire deck | [`KM.Nested.StripStatement`](../KM/Nested/ComparisonTargets.lean#L41) | [`KM.Nested.stripStatement_proved`](../KM/Nested/NearTies.lean#L40) |
| Count unordered action pairs for one player | [`KM.Nested.NearCountStatement`](../KM/Nested/ComparisonTargets.lean#L71) | [`KM.Nested.nearCountStatement_proved`](../KM/Nested/NearTies.lean#L124) |
| Last-card bound including boundary cards | [`KM.Nested.LastStatement`](../KM/Nested/ComparisonTargets.lean#L126) | [`KM.Nested.lastStatement_proved`](../KM/Nested/Comparison.lean#L116) |

## F. Applying the two comparisons

**Lines 222–227 and 169.** With $m=N-k\ge2$, matched child forecasts have distance at most $2d/J+e_{m-1}$. The parent inequality gives $p\le(r+p)/2+2d/J+e_{m-1}$. Descending from the last card proves $p\le r+e_m$ at arbitrary equal-depth prefixes with

```math
e_1=2(2d+1)C/J,\qquad e_m=2(2d/J+e_{m-1})\quad(m\ge2).
```

At identical prefixes, appending the same card cancels its contribution. Now $r_{\rm new}\le r+p\le2r+e_N$ by monotonicity of the error. From $r=0$ at the root, $r\le(2^k-1)e_N$ and $p\le2^k e_N$. These arguments include $N=1$. Averaging the product-law bound over actual prefixes and lengths yields

```math
\nu_\sigma=\frac1N\sum_{k=0}^{N-1} H^{-k}\sum_{s\text{ of length }k}P_s,\qquad
D(\nu_\sigma,\nu_{\tau})\le n2^{N-1}e_N.
```

| Mathematical step | Frozen proposition | Proof |
|---|---|---|
| One step of the backward inequality | [`KM.Nested.StepStatement`](../KM/Nested/ComparisonTargets.lean#L132) | [`KM.Nested.stepStatement_proved`](../KM/Nested/Comparison.lean#L154) |
| Backward induction at arbitrary pairs of prefixes | [`KM.Nested.BackwardStatement`](../KM/Nested/ComparisonTargets.lean#L138) | [`KM.Nested.backwardStatement_proved`](../KM/Nested/Comparison.lean#L175) |
| Forward induction at identical prefixes | [`KM.Nested.ForwardStatement`](../KM/Nested/ComparisonTargets.lean#L143) | [`KM.Nested.forwardStatement_proved`](../KM/Nested/Comparison.lean#L223) |
| Law of the original draw using full representatives | [`KM.Nested.NuStatement`](../KM/Nested/ForecastTargets.lean#L98) | [`KM.Nested.nu_eq`](../KM/Nested/Draw.lean#L66) |
| Remove unused suffixes and average over actual prefixes | [`KM.Nested.PrefixLawStatement`](../KM/Nested/ForecastTargets.lean#L93) | [`KM.Nested.nu_prefix`](../KM/Nested/Draw.lean#L70) |
| TV estimate on the original draw | [`KM.Nested.ListTVStatement`](../KM/Nested/ProofTargets.lean#L28) | [`KM.Nested.listTVStatement_proved`](../KM/Nested/Conclusion.lean#L28) |

## G. Parameters and the strict diameter bound

**Lines 229–235 and 185.** Choose $3ndb<\min\{\varepsilon,\rho/2\}$ first, then $N$ with $4n^2/(Nb^2)\le b$. For fixed $N$, the proof in [Parameters.lean](../KM/Nested/Parameters.lean) shows that the error at resolution $J$ is the error at resolution one divided by $J$. This gives a choice with $n2^{N-1}e_N<\rho/2$, independent of equilibrium selection.

A union bound over players and coordinates controls irregular lists. Transferring the all-regular event gives a lower bound on `KM.DiscreteProb.eventMass` for all players being normal. The complement has probability at most $(ndb+R)/(1+R)\le3ndb$. The proof needs only that every regular list is normal.

For each equilibrium, the outcome is $(\nu_\sigma+\chi_\sigma)/(1+R)$ with nonnegative added law of total mass $R$. This unnormalized representation includes $R=0$. [Conclusion.lean](../KM/Nested/Conclusion.lean) applies C to each equilibrium and supplies both optimality proofs to F. The same upper bound works for every pair,

```math
D(\mu_\sigma,\mu_\tau)\le B=\frac{n2^{N-1}e_N+R}{1+R}<\rho.
```

[Main.lean](../KM/Nested/Main.lean) applies [`KM.Elaboration.bne_exists_of_paper_actions`](../KM/FiniteBNE.lean) to the finite game from B. This makes [`KM.Elaboration.outcomeDistances`](../KM/Corollary.lean) nonempty. The proof uses `csSup_le` to bound its supremum by $B$ before taking the strict inequality. The witness for normality, existence and diameter is the same `KM.Nested.Experiment.game` throughout.

| Mathematical step | Frozen proposition | Proof |
|---|---|---|
| Choose $b$, $N$, $J$ in order | [`KM.Nested.ParametersStatement`](../KM/Nested/ProofTargets.lean#L47) | [`KM.Nested.parametersStatement_proved`](../KM/Nested/Parameters.lean#L59) |
| Bound the probability of any irregular list | [`KM.Nested.IrregularStatement`](../KM/Nested/MomentTargets.lean#L31) | [`KM.Nested.irregularStatement_proved`](../KM/Nested/Normality.lean#L13) |
| Bound the actual probability of any nonnormal type | [`KM.Nested.NormalBoundStatement`](../KM/Nested/ProofTargets.lean#L21) | [`KM.Nested.normalBoundStatement_proved`](../KM/Nested/Normality.lean#L75) |
| Split the actual outcome into list and added contributions | [`KM.Nested.OutcomeSplitStatement`](../KM/Nested/ProofTargets.lean#L34) | [`KM.Nested.outcomeSplitStatement_proved`](../KM/Nested/Outcomes.lean#L17) |
| Bound all equilibrium pairs using the two optimality proofs | [`KM.Nested.OutcomeTVStatement`](../KM/Nested/ProofTargets.lean#L40) | [`KM.Nested.outcomeTVStatement_proved`](../KM/Nested/Conclusion.lean#L52) |
| Take the supremum and prove strictness | [`KM.Nested.DiameterStatement`](../KM/Nested/ProofTargets.lean#L53) | [`KM.Nested.diameterStatement_proved`](../KM/Nested/Conclusion.lean#L64) |

## Source notes

The [reuse manifest](../checks/reused.sha256) identifies the files carried over unchanged from release `v2-261129`. An unpublished intermediate formalization of December 2026, called the intermediate version below, also used them. The new modules use the original model and the original [theorem predicate](../KM/V3/MainTargets.lean). No earlier comparison, game construction, induction or proof of Theorem 1 is imported.

- [GridMatch.lean](../KM/Nested/GridMatch.lean) adapts the cyclic grid shift from the intermediate version’s `Overlap.lean`, with the exact signed displacement and strict residual needed in D.
- [NearTies.lean](../KM/Nested/NearTies.lean) adapts the extreme-index and unordered-pair arguments of the intermediate version’s `AverageResponse.lean`. Each pair now selects a maximal payoff-row coordinate.
- [Commitments.lean](../KM/Nested/Commitments.lean) rederives the constant interim payoff and support argument of the intermediate version’s `ExperimentPayoffs.lean` for the restricted label space. Off-support extensions leave the prior and every conditional calculation unchanged.
- The [finite-sum identities](../KM/Nested/Averages.lean) and [moment proof](../KM/Nested/Moment.lean) use independent coordinate resampling. The [corollary](../KM/Nested/Corollary.lean) preserves the earlier argument and applies the nested-groups theorem. [Lemma 1](../KM/V3/Null.lean) remains independent.

Return to the [verification commands and scope](../README.md#reproduce-the-verification).
