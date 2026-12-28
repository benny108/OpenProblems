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

Consequently the squared expected excess has an unavoidable δ²/64 contribution in the worst case. This establishes the shift component only. Matching finite-sample menu and group penalties are still open.
