# Population shift in shared language-model routing

Bin Huang (@benny108), assisted by OpenAI Codex in mathematical analysis, writing and Lean verification. [OP-D1](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0032.json) · [Staged target](https://github.com/BoundlessResearch/OpenProblems/pull/1435) · [Lean source](Completion.lean)

The model follows the ordinal opinion-alignment motivation of [Santurkar et al. (2023)](https://proceedings.mlr.press/v202/santurkar23a.html). The deployment experiment and bounds below are specific to the proposed model.

## Missing answers

For each possible missing grade, impute that grade to every nonrespondent. For any actual completion with positive missing count, the completed empirical CDF is the average of these constant imputations weighted by the frequencies of its missing grades. Taking absolute differences and summing over ordinal cuts bounds the completed distance by the same average of the imputed distances. A maximizing constant imputation is feasible. With no missing answers all imputations coincide. See robustCompletion and worstGrade.

## Transfer upper bound

Normalized ordinal distance is in [0,1]. Under a per-group total variation budget δ, each fixed router's maximum group risk changes by at most δ. The same training sample law is used for both evaluations. For any learner and any fixed comparator, expected deployment excess is therefore at most expected source excess plus 2δ. See riskShift and excessTransfer.

## Why a linear shift penalty is necessary

The restricted three-token menu has two model types with cumulative probabilities (3/8,7/8) and (1/8,5/8). Duplicate the latter to fill any larger menu. Write x for the mixture's first cumulative probability. Its second is x+1/2. Against the three singleton grades 0, 1 and 2 the losses are respectively 3/4−x, 1/4 and 1/4+x.

All groups always supply grade 1 at training time. At deployment put mass δ on grade 0 if x ≤ 1/4, and on grade 2 otherwise, keeping the remaining mass on grade 1. This choice depends only on the learner's output on the deterministic training data. Both candidate worlds have complete responses and obey the budget. In the first case compare to the first model type, in the second to the second type. Each comparison gives excess at least δ/8, for any sample count. See shiftLower.

Consequently the squared expected excess has an unavoidable δ²/64 contribution in the worst case.

## A population cost even with two models

Theorem Groups.groupLower proves the isolated group lower bound in the staged target for every n ≥ 1 and g ≥ 2. Keep one prompt, no missingness, no shift, and two stochastic models. Write u = 8x − 2, so −1 ≤ u ≤ 1. A group returning grade 0 with probability (1+e)/2 and grade 2 otherwise has risk 1/2 − eu/8. Reversing the two probabilities gives 1/2 + eu/8.

In the baseline all groups have the first preference. In alternative i only group i reverses. A fixed comparator with u = 1 is optimal at baseline, while u = 0 gives risk 1/2 in all alternatives. If the baseline expected action is at most 3/4, baseline excess is at least e/32. Otherwise, we show that some alternative has expected action at least 1/4 and hence excess at least e/32.

Under the baseline let S be the sum of the g alternative likelihood ratios. Its mean is g. Distinct ratios have cross moment 1, while the diagonal second moment is Bⁿ with B = 1 + 4e²/(1−e²). Thus E[(S−g)²] = g(Bⁿ−1). When 4(Bⁿ−1) ≤ g, completing the square bounds the difference between the baseline expected action and the average alternative expected action by 1/2. This proves the dichotomy for any learner operating on the actual record sequence.

Take L = floor(log₂ g) and the least positive integer t with n ≤ t²L. Set e = 1/(8t). The proof bounds B^(4t²) by 2, hence B^(4n) ≤ g. The resulting squared expected excess is at least min(1,(1+L)/n)/524288. Constants are conservative.

Groups.groupDominant combines this with the shift construction for arbitrary menu sizes m when floor(log₂ m) ≤ L or the target rate is at most 2δ². The dominant-menu regime and the uniform learning upper bound remain open. These are local Lean checks of the population model in [PR #1435](https://github.com/BoundlessResearch/OpenProblems/pull/1435), pending official review.
