# Proof map

The two proofs in the paper are divided into steps. This page lists the steps in about the order of the paper. Each row gives a step, its statement in Lean and its proof in Lean, with links to the lines in the source.

A statement is a definition whose name ends in `Statement`. Its proof is a theorem with the same name, a lower-case first letter and the ending `_proved`. The script [check-project.sh](../scripts/check-project.sh) verifies that each theorem proves exactly the statement next to it. It also verifies that the proofs of Theorem 1(a) and Theorem 1(b) use the theorems of their steps, which means that these theorems occur in the proofs directly or through other theorems. The exceptions are four statements of part (b), marked with an asterisk, that are proved but not used. Whether a statement says the same as the step in the paper has to be judged by reading both.

- [Notation](#notation)
- [Theorem 1(a)](#theorem-1a) and [Theorem 1(b)](#theorem-1b)
- [Corollary 1](#corollary-1) and [further results](#further-results)
- [Where the Lean proofs differ from the text](#where-the-lean-proofs-differ-from-the-text)
- [Labels in the comments](#labels-in-the-comments)

## Notation

| Paper | Part (a) | Part (b) |
|---|---|---|
| $N$ and $J$ | `H + 1` and `J` | `H + 1` and `J` |
| $d$ | [`dimA`](../KM/PartA/GridTargets.lean#L22) | [`dimB`](../KM/PartB/GridTargets.lean#L22) |
| $W$ | [`width`](../KM/PartA/MatchingTargets.lean#L39) | [`widthB`](../KM/PartB/GridTargets.lean#L20) |
| The step $h$ of the grid | [`mesh`](../KM/PartA/GridTargets.lean#L23) | [`mesh`](../KM/PartA/GridTargets.lean#L23) |
| The points of the grid $\Xi$ | [`grid`](../KM/PartA/GridTargets.lean#L24) | [`gridB`](../KM/PartB/GridTargets.lean#L21) |
| A signal | [`Sig`](../KM/PartA/GridTargets.lean#L19) | [`SigB`](../KM/PartB/GridTargets.lean#L13) |
| A type of player $i$ | [`Ty`](../KM/PartA/ElaborationTargets.lean#L18) | [`TyB`](../KM/PartB/PriorTargets.lean#L103) |
| The common prior $P$ | [`rawPrior`](../KM/PartA/ExperimentTargets.lean#L29) | [`priorB`](../KM/PartB/PriorTargets.lean#L120) |
| The payoffs $`u_i(a,t)`$ | [`perturbed`](../KM/PartA/ElaborationTargets.lean#L25) | [`payoffB`](../KM/PartB/PriorTargets.lean#L152) |
| The elaboration $E$ | [`gameA`](../KM/PartA/ElaborationTargets.lean#L43) | [`gameB`](../KM/PartB/PriorTargets.lean#L168) |
| The payoff shocks | [`shock`](../KM/PartA/ElaborationTargets.lean#L21) | |
| The average $\bar w$, typical sequences | | [`mean`](../KM/PartB/GridTargets.lean#L37), [`typical`](../KM/PartB/GridTargets.lean#L40) |
| $\omega(w)$ and $\Omega$ | | [`omega`](../KM/PartB/GridTargets.lean#L43), [`bigOmega`](../KM/PartB/GridTargets.lean#L46) |
| The average actions $`Q_i^\sigma(s)`$ | [`Q`](../KM/PartA/ExperimentTargets.lean#L66) | [`Q`](../KM/PartA/ExperimentTargets.lean#L66) |
| $F(q)$ | [`F`](../KM/PartA/GridTargets.lean#L38) | |
| $`G_i(a_i,y)`$ | | [`G`](../KM/PartB/GridTargets.lean#L49) |
| $`X^\sigma(s)`$ | [`X`](../KM/PartA/BeliefTargets.lean#L47) | [`X`](../KM/PartB/GridTargets.lean#L57) |
| $`\mu^\sigma(s)`$ and $`\mathbb{E}_z[\mu^\sigma(sz)]`$ | [`mu`](../KM/PartA/ExperimentTargets.lean#L86), [`cont`](../KM/PartA/ExperimentTargets.lean#L89) | [`mu`](../KM/PartA/ExperimentTargets.lean#L86), [`cont`](../KM/PartA/ExperimentTargets.lean#L89) |
| $p$ | [`pDist`](../KM/PartA/MatchingTargets.lean#L47) | [`pDist`](../KM/PartA/MatchingTargets.lean#L47) |
| $\Delta$ | [`delta`](../KM/PartA/MatchingTargets.lean#L49) | [`diffB`](../KM/PartB/RankTargets.lean#L38) |
| The shift $m$ | [`move`](../KM/PartA/MatchingTargets.lean#L54) | [`moveB`](../KM/PartB/RankTargets.lean#L42) |
| $\mathcal{B}$ and $\lambda$ | [`matched`](../KM/PartA/MatchingTargets.lean#L19), [`loss`](../KM/PartA/MatchingTargets.lean#L22) | [`matched`](../KM/PartA/MatchingTargets.lean#L19), [`loss`](../KM/PartA/MatchingTargets.lean#L22) |
| $\alpha$ and $`e_k`$ | [`alpha`](../KM/PartA/MatchingTargets.lean#L81), [`errA`](../KM/PartA/ComparisonTargets.lean#L11) | [`alphaB`](../KM/PartB/RankTargets.lean#L29), [`errB`](../KM/PartB/RankTargets.lean#L32) |
| The number $H$ of pairs of actions | | [`pairCount`](../KM/PartB/RankTargets.lean#L23) |

- In the source, `H` is $N-1$. It is not the number $H$ of Appendix A.
- Sequences are numbered from 0. A sequence of length $k$ is a function on `Fin k`. The function [`pref`](../KM/PartA/GridTargets.lean#L9) returns the first terms of a sequence, and [`extend`](../KM/PartA/GridTargets.lean#L12) appends a signal.
- A signal is stored as the indices of its grid points, and the shift $m$ is measured in steps of the grid.
- Comments in the source call a sequence of signals a word, a type an observation, and a private shock a private entry.
- A distribution on a finite set is a function with real values and the property `IsProbability`. The total variation distance is `tv`, and the product of the mixed actions `q` is `jointLaw q`.
- The two strategy profiles that the paper calls $\sigma$ and $\tilde\sigma$ are `σ` and `τ`. The two sequences $s$ and $\tilde s$ are `s` and `t`.
- The argument `v` of the elaborations is a proof that the prior and the payoffs satisfy the definition of an elaboration. Steps P4 and B6 provide it for every $J\ge1$.

## Theorem 1(a)

The proof is Section 4.1 of the paper. The source is in the folder [KM/PartA](../KM/PartA).

### Elaboration

| Step | Paper | Statement | Proof |
|---|---|---|---|
| P1 | The grid is symmetric around $0$ and has mean $0$. | [`GridStatement`](../KM/PartA/GridTargets.lean#L27) | [`gridStatement_proved`](../KM/PartA/Grid.lean#L9) |
| P2 | The experiment. It defines a probability distribution, and $L$ is uniformly distributed. | [`experimentStatement`](../KM/PartA/ExperimentTargets.lean#L42) | [`experimentStatement_proved`](../KM/PartA/Experiment.lean#L121) |
| P3 | Properties (i) and (ii) of the types conditional on $L=k$. | [`conditionalTypesStatement`](../KM/PartA/ExperimentTargets.lean#L54) | [`conditionalTypesStatement_proved`](../KM/PartA/Experiment.lean#L153) |
| P4 | The types, the common prior and the payoffs define an elaboration. | [`ConstructionStatement`](../KM/PartA/ElaborationTargets.lean#L53) | [`constructionStatement_proved`](../KM/PartA/Elaboration.lean#L15) |
| P5 | **Lemma 1**, with the characterization of $\eta$-normal types and the bound from Chebyshev's inequality. | [`ElaborationStatement`](../KM/PartA/ElaborationTargets.lean#L58) | [`elaborationStatement_proved`](../KM/PartA/Elaboration.lean#L122) |

### Beliefs and Expected Payoffs

| Step | Paper | Statement | Proof |
|---|---|---|---|
| P6 | Every type assigns probability $1/N$ to each value of $L$. | [`PosteriorStatement`](../KM/PartA/BeliefTargets.lean#L23) | [`posteriorStatement_proved`](../KM/PartA/Beliefs.lean#L18) |
| P7 | The belief of a type about the opponents' action profile. | [`BeliefStatement`](../KM/PartA/BeliefTargets.lean#L39) | [`beliefStatement_proved`](../KM/PartA/Beliefs.lean#L52) |
| P8 | **Lemma 2.** | [`ExpectedPayoffStatement`](../KM/PartA/BeliefTargets.lean#L52) | [`expectedPayoffStatement_proved`](../KM/PartA/Beliefs.lean#L71) |
| P9 | The recursion for the cumulative payoffs, and their value at full sequences. | [`CumulativeStatement`](../KM/PartA/BeliefTargets.lean#L61) | [`cumulativeStatement_proved`](../KM/PartA/Beliefs.lean#L75) |
| P10 | A strategy profile is a BNE if and only if every type maximizes the cumulative payoffs. | [`BneStatement`](../KM/PartA/BeliefTargets.lean#L71) | [`bneStatement_proved`](../KM/PartA/Beliefs.lean#L79) |

### Action Distributions Conditional on Shared Signals

| Step | Paper | Statement | Proof |
|---|---|---|---|
| P11 | For the empty sequence, $`\mu^\sigma(\varnothing)`$ is the outcome. | [`EmptyOutcomeStatement`](../KM/PartA/BeliefTargets.lean#L78) | [`emptyOutcomeStatement_proved`](../KM/PartA/Beliefs.lean#L83) |
| P12 | **Lemma 3**, for any nonempty finite set of signals. | [`decompositionStatement`](../KM/PartA/ExperimentTargets.lean#L96) | [`decompositionStatement_proved`](../KM/PartA/Decomposition.lean#L296) |

### Comparison of Two Equilibria

| Step | Paper | Statement | Proof |
|---|---|---|---|
| P13 | The choice of $W$. | [`widthStatement`](../KM/PartA/MatchingTargets.lean#L43) | [`widthStatement_proved`](../KM/PartA/Matching.lean#L311) |
| P14 | **Lemma 5**, for arbitrary cumulative payoffs and mixed actions. | [`matchingStatement`](../KM/PartA/MatchingTargets.lean#L60) | [`matchingStatement_proved`](../KM/PartA/Matching.lean#L438) |
| P14 | **Lemma 5**, for two strategy profiles and two sequences. | [`WordMatchingStatement`](../KM/PartA/ComparisonTargets.lean#L28) | [`wordMatchingStatement_proved`](../KM/PartA/Comparison.lean#L12) |
| P15 | **Lemma 6**, for signals with any finite number of components. | [`averagingStatement`](../KM/PartA/MatchingTargets.lean#L26) | [`averagingStatement_proved`](../KM/PartA/Matching.lean#L40) |

### Proof of Lemma 4

| Step | Paper | Statement | Proof |
|---|---|---|---|
| P16 | At most the fraction $\alpha$ of the signals leaves some player with a payoff gap of at most $2Nh$. | [`nearTieStatement`](../KM/PartA/MatchingTargets.lean#L85) | [`nearTieStatement_proved`](../KM/PartA/Matching.lean#L180) |
| P17 | Let $s$ and $\tilde s$ be sequences of length $N-1$ whose cumulative payoffs differ by at most $(N-1)h$ in every component, and let $z\in\mathcal{B}$. If the payoff gap of player $i$ at $z$ exceeds $2Nh$, then her type $`t_i(sz)`$ in the BNE $\sigma$ and her type $`t_i(\tilde s(z+m))`$ in the BNE $\tilde\sigma$ play the same action with probability one. | [`SameActionStatement`](../KM/PartA/ComparisonTargets.lean#L43) | [`sameActionStatement_proved`](../KM/PartA/Comparison.lean#L33) |
| P18 | **Lemma 4.** | [`ComparisonStatement`](../KM/PartA/ComparisonTargets.lean#L56) | [`comparisonStatement_proved`](../KM/PartA/Induction.lean#L65) |
| P19 | Lemma 4 for sequences of length $N-1$. | [`LastWordStatement`](../KM/PartA/ComparisonTargets.lean#L64) | [`lastWordStatement_proved`](../KM/PartA/Comparison.lean#L72) |
| P19 | The induction step from $k+1$ to $k$. | [`StepStatement`](../KM/PartA/ComparisonTargets.lean#L76) | [`stepStatement_proved`](../KM/PartA/Induction.lean#L36) |

### Completion of Proof

| Step | Paper | Statement | Proof |
|---|---|---|---|
| P20 | The TV distance between the outcomes of any two BNEs is at most $(2n)^N d(2N+1)/J$. | [`OutcomeBoundStatement`](../KM/PartA/ComparisonTargets.lean#L91) | [`outcomeBoundStatement_proved`](../KM/PartA/Induction.lean#L73) |
| P21 | **Theorem 1(a)**, with the choice of $W$, $N$ and $J$. | [`MainTheoremAStatement`](../KM/PartA/MainTargets.lean#L59) | [`mainTheoremAStatement_proved`](../KM/PartA/Completion.lean#L27) |

## Theorem 1(b)

The proof is Appendix A of the paper. The source is in the folder [KM/PartB](../KM/PartB). Lemmas 3 and 6 and the experiment are taken from part (a), as in the paper.

### Elaboration

| Step | Paper | Statement | Proof |
|---|---|---|---|
| B1 | The grid has step $h$ and mean $b$, and its points are within $W/2$ of $b$. | [`SignalStatement`](../KM/PartB/GridTargets.lean#L24) | [`signalStatement_proved`](../KM/PartB/Grid.lean#L13) |
| B2 | The experiment. | [`DrawStatement`](../KM/PartB/GridTargets.lean#L31) | [`drawStatement_proved`](../KM/PartB/Grid.lean#L36) |
| B3 | Properties (i) and (ii) of the sequences conditional on $L=k$. | [`TypesStatement`](../KM/PartB/GridTargets.lean#L34) | [`typesStatement_proved`](../KM/PartB/Grid.lean#L40) |
| B4 | The definitions of $\bar w$ and of typical sequences. | [`mean`](../KM/PartB/GridTargets.lean#L37), [`typical`](../KM/PartB/GridTargets.lean#L40) | |
| B5 | In the commitment component, the type profile does not depend on the player's own action in $c$. | [`ComProfileStatement`](../KM/PartB/PriorTargets.lean#L29) \* | [`comProfileStatement_proved`](../KM/PartB/Prior.lean#L20) |
| B5 | The masses of the two components are nonnegative. | [`MainNonnegStatement`](../KM/PartB/PriorTargets.lean#L51)<br>[`AtomNonnegStatement`](../KM/PartB/PriorTargets.lean#L54)<br>[`ComNonnegStatement`](../KM/PartB/PriorTargets.lean#L57) | [`mainNonnegStatement_proved`](../KM/PartB/Prior.lean#L40)<br>[`atomNonnegStatement_proved`](../KM/PartB/Prior.lean#L46)<br>[`comNonnegStatement_proved`](../KM/PartB/Prior.lean#L53) |
| B5 | In the main component, every player has a sequence type. | [`MainSupportStatement`](../KM/PartB/PriorTargets.lean#L60) \* | [`mainSupportStatement_proved`](../KM/PartB/Prior.lean#L66) |
| B5 | In the commitment component, exactly one player has a sequence type and at least one player has a commitment type. | [`UniqueSequenceStatement`](../KM/PartB/PriorTargets.lean#L63)<br>[`CommitmentSupportStatement`](../KM/PartB/PriorTargets.lean#L66) | [`uniqueSequenceStatement_proved`](../KM/PartB/Prior.lean#L81)<br>[`commitmentSupportStatement_proved`](../KM/PartB/Prior.lean#L89) |
| B5 | The two components assign their masses to disjoint sets of type profiles. | [`DisjointStatement`](../KM/PartB/PriorTargets.lean#L69) \* | [`disjointStatement_proved`](../KM/PartB/Prior.lean#L97) |
| B5 | The mass of a sequence type in each component. | [`RawMainAtStatement`](../KM/PartB/PriorTargets.lean#L72)<br>[`RawComAtStatement`](../KM/PartB/PriorTargets.lean#L76) | [`rawMainAtStatement_proved`](../KM/PartB/Prior.lean#L141)<br>[`rawComAtStatement_proved`](../KM/PartB/Prior.lean#L155) |
| B5 | The total masses $1$ and $\Omega$ of the components. | [`MainTotalStatement`](../KM/PartB/PriorTargets.lean#L81)<br>[`ComTotalStatement`](../KM/PartB/PriorTargets.lean#L84) | [`mainTotalStatement_proved`](../KM/PartB/Prior.lean#L161)<br>[`comTotalStatement_proved`](../KM/PartB/Prior.lean#L168) |
| B5 | The sum of the components divided by $1+\Omega$ is a probability distribution, under which every sequence type has positive probability. | [`PriorBeforeNonnegStatement`](../KM/PartB/PriorTargets.lean#L93)<br>[`PriorBeforeTotalStatement`](../KM/PartB/PriorTargets.lean#L96)<br>[`SequencePositiveStatement`](../KM/PartB/PriorTargets.lean#L99) | [`priorBeforeNonnegStatement_proved`](../KM/PartB/Prior.lean#L182)<br>[`priorBeforeTotalStatement_proved`](../KM/PartB/Prior.lean#L187)<br>[`sequencePositiveStatement_proved`](../KM/PartB/Prior.lean#L307) |
| B5 | Removing the commitment types with probability zero changes no expectation. The remaining types have positive probability. | [`RestrictionStatement`](../KM/PartB/PriorTargets.lean#L123)<br>[`MainAtStatement`](../KM/PartB/PriorTargets.lean#L128)<br>[`ComAtStatement`](../KM/PartB/PriorTargets.lean#L132)<br>[`PriorNonnegStatement`](../KM/PartB/PriorTargets.lean#L137)<br>[`PriorTotalStatement`](../KM/PartB/PriorTargets.lean#L140)<br>[`RetainedMarginalStatement`](../KM/PartB/PriorTargets.lean#L143)<br>[`RetainedPositiveStatement`](../KM/PartB/PriorTargets.lean#L147) | [`restrictionStatement_proved`](../KM/PartB/Prior.lean#L315)<br>[`mainAtStatement_proved`](../KM/PartB/Prior.lean#L365)<br>[`comAtStatement_proved`](../KM/PartB/Prior.lean#L378)<br>[`priorNonnegStatement_proved`](../KM/PartB/Prior.lean#L323)<br>[`priorTotalStatement_proved`](../KM/PartB/Prior.lean#L326)<br>[`retainedMarginalStatement_proved`](../KM/PartB/Prior.lean#L332)<br>[`retainedPositiveStatement_proved`](../KM/PartB/Prior.lean#L342) |
| B6 | $`G_i(a_i,\cdot)`$ is linear. At a product distribution, it is the expected payoff against independent opponents. | [`GLinearStatement`](../KM/PartB/ExpectedTargets.lean#L12)<br>[`GProductStatement`](../KM/PartB/ExpectedTargets.lean#L16) | [`gLinearStatement_proved`](../KM/PartB/Beliefs.lean#L21)<br>[`gProductStatement_proved`](../KM/PartB/Beliefs.lean#L38) |
| B6 | The types, the common prior and the payoffs define an elaboration. | [`PayoffBoundedStatement`](../KM/PartB/PriorTargets.lean#L157)<br>[`ConstructionStatement`](../KM/PartB/PriorTargets.lean#L176) | [`payoffBoundedStatement_proved`](../KM/PartB/Prior.lean#L444)<br>[`constructionStatement_proved`](../KM/PartB/Prior.lean#L457) |
| B7 | **Lemma A.** The type space is finite, and $\Omega\le2ndb$. Typical sequence types are normal. In the experiment, some player's sequence is atypical with probability at most $ndW^2/(4Nb^2)$. If $N\ge W^2/(4b^3)$, then $E$ is an $\varepsilon$-elaboration for every $\varepsilon\ge3ndb$. | [`FiniteStatement`](../KM/PartB/EventTargets.lean#L11)<br>[`OmegaStatement`](../KM/PartB/EventTargets.lean#L14)<br>[`NormalStatement`](../KM/PartB/EventTargets.lean#L19)<br>[`TailStatement`](../KM/PartB/EventTargets.lean#L26)<br>[`ElaborationStatement`](../KM/PartB/EventTargets.lean#L32) | [`finiteStatement_proved`](../KM/PartB/Elaboration.lean#L13)<br>[`omegaStatement_proved`](../KM/PartB/Elaboration.lean#L18)<br>[`normalStatement_proved`](../KM/PartB/Elaboration.lean#L39)<br>[`tailStatement_proved`](../KM/PartB/Tail.lean#L88)<br>[`elaborationStatement_proved`](../KM/PartB/Elaboration.lean#L89) |

### Beliefs and Expected Payoffs

| Step | Paper | Statement | Proof |
|---|---|---|---|
| B8 | The average actions of the sequence types. | [`AverageStatement`](../KM/PartB/GridTargets.lean#L52) | [`averageStatement_proved`](../KM/PartB/Grid.lean#L44) |
| B9 | Conditional on the main component, a sequence type assigns probability $1/N$ to each value of $L$, and her belief about the opponents' actions is as in part (a). | [`LengthPosteriorStatement`](../KM/PartB/ExpectedTargets.lean#L26)<br>[`OpponentBeliefStatement`](../KM/PartB/ExpectedTargets.lean#L41)<br>[`MainLawStatement`](../KM/PartB/ExpectedTargets.lean#L64) | [`lengthPosteriorStatement_proved`](../KM/PartB/Beliefs.lean#L72)<br>[`opponentBeliefStatement_proved`](../KM/PartB/Beliefs.lean#L100)<br>[`mainLawStatement_proved`](../KM/PartB/Expected.lean#L39) |
| B9 | If $\omega(w)>0$, then conditional on the sequence type $w$ and on the commitment component, every opponent has a commitment type. | [`CommitmentLawStatement`](../KM/PartB/ExpectedTargets.lean#L72) \* | [`commitmentLawStatement_proved`](../KM/PartB/Expected.lean#L65) |
| B9 | A sequence type assigns probability $1/(1+\omega(w))$ to the main component. | [`MainProbStatement`](../KM/PartB/ExpectedTargets.lean#L59) | [`mainProbStatement_proved`](../KM/PartB/Expected.lean#L30) |
| B10 | The expected payoff of a sequence type in the game $g$ conditional on the main component. | [`MainPayoffStatement`](../KM/PartB/ExpectedTargets.lean#L79) | [`mainPayoffStatement_proved`](../KM/PartB/Expected.lean#L80) |
| B10 | **Lemma B.** | [`ExpectedPayoffStatement`](../KM/PartB/ExpectedTargets.lean#L90) | [`expectedPayoffStatement_proved`](../KM/PartB/Expected.lean#L133) |
| B11 | The recursion for the cumulative weights. If every commitment type plays the action to which it is committed, then $`G_i(a_i,X^\sigma(w))`$ is $N(1+\omega(w))$ times the expected payoff of the sequence type $w$ from action $`a_i`$. | [`CumulativeStatement`](../KM/PartB/GridTargets.lean#L60)<br>[`TerminalPayoffStatement`](../KM/PartB/ExpectedTargets.lean#L99) | [`cumulativeStatement_proved`](../KM/PartB/Grid.lean#L52)<br>[`terminalPayoffStatement_proved`](../KM/PartB/Expected.lean#L141) |
| B12 | A strategy profile is a BNE if and only if every commitment type plays the action to which it is committed and every sequence type maximizes $`G_i(\cdot,X^\sigma(w))`$. | [`BneStatement`](../KM/PartB/ExpectedTargets.lean#L106) | [`bneStatement_proved`](../KM/PartB/Expected.lean#L149) |

### Comparison of Two Equilibria

| Step | Paper | Statement | Proof |
|---|---|---|---|
| B13 | For the empty sequence, $`\mu^\sigma(\varnothing)`$ is the distribution of the action profile conditional on the main component. | [`MainOutcomeStatement`](../KM/PartB/EventTargets.lean#L46) | [`mainOutcomeStatement_proved`](../KM/PartB/Outcome.lean#L76) |
| B14 | **Lemma 3** for the experiment of part (b). | [`SharedStatement`](../KM/PartB/GridTargets.lean#L65) | [`sharedStatement_proved`](../KM/PartB/Grid.lean#L73) |
| B15 | The number of pairs of distinct actions of the same player. | [`PairCountStatement`](../KM/PartB/RankTargets.lean#L26) | [`pairCountStatement_proved`](../KM/PartB/Rank.lean#L12) |
| B16 | The difference between the cumulative weights after one more signal. | [`DifferenceStatement`](../KM/PartB/RankTargets.lean#L55) | [`differenceStatement_proved`](../KM/PartB/Rank.lean#L27) |
| B17 | **Lemma D**(i), (ii) and (iii). | [`MatchingDistanceStatement`](../KM/PartB/RankTargets.lean#L62)<br>[`MatchingShiftStatement`](../KM/PartB/RankTargets.lean#L67)<br>[`MatchingLossStatement`](../KM/PartB/RankTargets.lean#L76) | [`matchingDistanceStatement_proved`](../KM/PartB/Rank.lean#L32)<br>[`matchingShiftStatement_proved`](../KM/PartB/Rank.lean#L40)<br>[`matchingLossStatement_proved`](../KM/PartB/Rank.lean#L82) |
| B18 | **Lemma 6** for the signals of part (b). | [`AveragingBStatement`](../KM/PartB/RankTargets.lean#L84) | [`averagingBStatement_proved`](../KM/PartB/Rank.lean#L102) |
| B19 | At most $(2dN+1)J^{d-1}$ signals leave two given actions of a player nearly tied, for an arbitrary vector $D\ne0$. | [`NearTieStatement`](../KM/PartB/RankTargets.lean#L95) | [`nearTieStatement_proved`](../KM/PartB/Rank.lean#L150) |
| B20 | **Lemma E.** | [`RankingStatement`](../KM/PartB/RankTargets.lean#L101) | [`rankingStatement_proved`](../KM/PartB/Rank.lean#L267) |
| B21 | Lemma C for sequences of length $N-1$. | [`LastSignalStatement`](../KM/PartB/ComparisonTargets.lean#L14) | [`lastSignalStatement_proved`](../KM/PartB/Comparison.lean#L42) |
| B22 | The induction step from $k+1$ to $k$. | [`StepStatement`](../KM/PartB/ComparisonTargets.lean#L30) | [`stepStatement_proved`](../KM/PartB/Comparison.lean#L80) |
| B23 | **Lemma C.** | [`ComparisonStatement`](../KM/PartB/ComparisonTargets.lean#L43) | [`comparisonStatement_proved`](../KM/PartB/Comparison.lean#L115) |

### Completion of Proof

| Step | Paper | Statement | Proof |
|---|---|---|---|
| B24 | The outcome is a mixture of the distributions conditional on the two components, with weights $1/(1+\Omega)$ and $\Omega/(1+\Omega)$. If $\Omega=0$, then the second distribution is arbitrary. | [`OutcomeStatement`](../KM/PartB/EventTargets.lean#L55) | [`outcomeStatement_proved`](../KM/PartB/Outcome.lean#L114) |
| B24 | The TV distance between the outcomes of any two BNEs is at most $`e_0+\Omega`$. | [`OutcomeBoundStatement`](../KM/PartB/ComparisonTargets.lean#L50) | [`outcomeBoundStatement_proved`](../KM/PartB/Final.lean#L26) |
| B25 | **Theorem 1(b)**, with the choice of $b$, $N$ and $J$ in [`main_of_bounds`](../KM/PartB/Completion.lean#L25). | [`MainTheoremStatement`](../KM/V3/MainTargets.lean#L18) | [`mainTheoremStatement_proved`](../KM/PartB/Final.lean#L45) |

## Corollary 1

| Step | Paper | Statement | Proof |
|---|---|---|---|
| P22 | **Corollary 1(a).** | [`StrictlyRobustUniqueStatement`](../KM/PartA/MainTargets.lean#L86) | [`strictlyRobustUniqueStatement_proved`](../KM/PartA/Uniqueness.lean#L57) |
| P22 | Corollary 1(a), only elaborations with finite type spaces. | [`FiniteStrictlyRobustUniqueStatement`](../KM/PartA/MainTargets.lean#L93) | [`finiteStrictlyRobustUniqueStatement_proved`](../KM/PartA/Uniqueness.lean#L51) |
| B26 | **Corollary 1(b).** | [`RobustDistributionUniqueStatement`](../KM/V3/CorollaryTargets.lean#L39) | [`robustDistributionUniqueStatement_proved`](../KM/PartB/Final.lean#L50) |
| B26 | Corollary 1(b), only elaborations with finite type spaces. | [`FiniteRobustDistributionUniqueStatement`](../KM/V3/CorollaryTargets.lean#L32) | [`finiteRobustDistributionUniqueStatement_proved`](../KM/PartB/Final.lean#L54) |

## Further results

| Paper | Statement | Proof |
|---|---|---|
| At most one mixed action profile is robust in a generic game. | [`RobustMixedProfileUniqueStatement`](../KM/V3/CorollaryTargets.lean#L46) | [`robustMixedProfileUniqueStatement_proved`](../KM/PartB/MixedProfile.lean#L34) |
| The same result with finite type spaces. | [`FiniteRobustMixedProfileUniqueStatement`](../KM/PartB/MixedProfileTargets.lean#L25) | [`finiteRobustMixedProfileUniqueStatement_proved`](../KM/PartB/MixedProfile.lean#L28) |
| The games that are not generic form a Lebesgue null set. | [`NullStatement`](../KM/V3/MainTargets.lean#L23) | [`nullStatement_proved`](../KM/V3/Null.lean#L33) |

Every elaboration with a finite type space has a BNE by [`bne_exists_of_paper_actions`](../KM/FiniteBNE.lean#L100) in [KM/FiniteBNE.lean](../KM/FiniteBNE.lean). The proof uses Brouwer's fixed-point theorem.

## Where the Lean proofs differ from the text

The Lean proofs follow the argument of the paper step by step. Some statements are more general than the text. For example, they allow $N=1$, and the induction steps hold for all strategy profiles. The main differences are the following. None of them changes a conclusion or a constant.

- **Chebyshev's inequality in Lemmas 1 and A.** The paper adds the variances of independent numbers. Lean expands the square of the sum and removes the mixed terms by reflecting the grid around its center.
- **Property (ii) of the types.** Steps P3 and B3 prove it. Later steps do not quote it and use the same product formula for the distribution of the types directly.
- **The event $`C_s`$.** The paper defines it by the first $k$ signals of player 1. Lean defines it by the signals that the players share. This is the same event because it requires $L\ge k$.
- **Lemma 3(i).** The paper uses that the type of a player is uniformly distributed conditional on the event $`C_s\cap\{L=\ell\}`$. Lean fixes all shared signals first and then averages over the shared sequences that begin with $s$.
- **Lemma 5(i).** The paper replaces the mixed actions of the opponents one at a time and adds up the changes in the expected payoff. Lean adds up the changes in the distribution of the opponents' actions and multiplies the sum by the payoff range $M$ once.
- **Step P16.** The paper fixes all components of a signal but one and counts the grid points in an interval that begins at the largest payoff from the other actions. Lean bounds the distance between any two of these grid points, which gives the same number.
- **Lemma 6.** The paper extends the matching of the signals to an arbitrary bijection. Lean uses the cyclic shift of the grid in each component.
- **Lemma E.** The paper shows that both functions rank any two actions in the same way, so that they have the same unique maximizer. Lean takes a maximizer of one function and applies the same comparison to this action and each other action.
- **Corollary 1.** Lean first proves the version in which robustness is required only against elaborations with finite type spaces. It derives the corollary from this version.

The proof of Theorem 1(b) does not use the four statements with an asterisk because it uses the same facts in another form.

- `ComProfileStatement`: [`rawCom`](../KM/PartB/PriorTargets.lean#L47) defines the mass of a type profile in the commitment component as a sum over all action profiles $c$, so that the masses that differ only in $`c_i`$ are added by definition.
- `MainSupportStatement` and `DisjointStatement`: the lemmas [`main_eq_ite`](../KM/PartB/Prior.lean#L249) and [`com_eq_ite`](../KM/PartB/Prior.lean#L255) separate the two components by whether every player has a sequence type.
- `CommitmentLawStatement`: Lemma B adds the masses of the commitment component directly, as the paper does.

## Labels in the comments

Comments in the source refer to the paper by the labels of its TeX file. Labels with `a_` belong to Section 4.1, and labels with `b_` belong to Appendix A. Other labels include `sec:model` and `sec:main_result` for Sections 2 and 3, `def:elaboration`, `def:normal` and `def:robust` for Definitions 1 to 3, `thm:main` for Theorem 1 and `cor:main` for Corollary 1. The lemmas have the following labels.

| Lemma | Label | Lemma | Label |
|---|---|---|---|
| 1 | `lem:a_elaboration` | A | `lem:b_elaboration` |
| 2 | `lem:a_expected_payoff` | B | `lem:b_expected_payoff` |
| 3 | `lem:a_decomposition` | C | `lem:b_comparison` |
| 4 | `lem:a_comparison` | D | `lem:b_matching` |
| 5 | `lem:a_matching` | E | `lem:b_ranking` |
| 6 | `lem:a_averaging` | | |

The files directly in `KM/` and the files in `KM/V3/` are taken from earlier releases without changes. Their comments refer to earlier versions of the paper.
