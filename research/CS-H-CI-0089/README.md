# CS-H-CI-0089 · A matching joint lower bound in a balanced binary submodel

Bin Huang (@benny108). AI-assisted by OpenAI Codex (derivation, Lean code and checks). Research note for [C11](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0089.json), [attempt #1438](https://github.com/BoundlessResearch/OpenProblems/issues/1438). The catalogue and its §18.2 proposal are credited to Boundless Research under the [repository licence](https://github.com/BoundlessResearch/OpenProblems/blob/main/LICENSE). For the broader texts-as-treatments setting see [Causal Inference with Generative Artificial Intelligence](https://arxiv.org/abs/2410.00903).

## Observation model and estimand

Consider 2n equally weighted contexts, n positive. Each has two text variants, one with the true binary treatment feature and one without, with complementary binary potential outcomes. Both variants are evaluated. Only the extracted feature and machine label on the first variant are observed, with the second pair obtained by complementing both bits. No raw text or gold labels are available to the estimator. Treatment is defined by the feature within each pair. This assumes the variants differ causally only through that feature.

A gold pair (t,y) determines the two outcomes Y(t)=y and Y(1−t)=1−y. Thus Y(1)−Y(0) is +1 for t=y and −1 otherwise. The target is the mean of these signed contrasts. On at most g contexts the extracted feature is wrong, and on at most a contexts the annotation is wrong. Errors may be dependent. Assume g+a≤n.

## Exact worst-case absolute error

The minimax radius is (g+a)/n, twice the sum of the two context-level error fractions. The mean proxy contrast attains it. A single wrong bit changes the signed contrast by two. Two wrong bits on the same context cancel. At most g+a contexts can change sign, proving the upper bound.

For the lower bound repeat the same two observed pairs (0,1),(0,0) in each of n blocks. Allocate g blocks to feature errors and a disjoint blocks to annotation errors. In the positive world flip the allocated bit on the first context in each allocated block to obtain gold. In the negative world flip it on the second instead. Each affected block has gold sum +2 or −2 respectively. The other blocks have zero sum. The two worlds have identical observations and targets ±(g+a)/n. The triangle inequality forces at least this error for one world even for real-valued estimates, and also for randomized estimates under expected absolute loss.

This lower bound allows simultaneous, disjoint errors. It does not assert pointwise non-cancellation. It concerns deterministic representation and annotation budgets, without sampling uncertainty, learned nuisance functions or a gold validation sample. It does not settle the unrestricted C11 question or claim a proof of the full Theorem 64.

## Verification

Run Lean 4.36.0 on Joint.lean. Joint.minimax proves the unnormalized integer minimax statement for all n,g,a satisfying the budget constraint. The two explicit worlds and the universal upper bound are checked. The causal interpretation, normalization and real/randomized extension above are paper arguments. The repository CLI check passed locally. The theorem uses propext, Classical.choice and Quot.sound.
