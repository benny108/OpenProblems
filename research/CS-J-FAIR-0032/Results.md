# Learning a shared language-model router under population shift

Bin Huang (@benny108), assisted by OpenAI Codex in mathematical analysis, writing and Lean verification. [OP-D1](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0032.json) · [Staged target](https://github.com/BoundlessResearch/OpenProblems/pull/1435) · [Lean source](Full.lean)

The model follows the ordinal opinion-alignment motivation of [Santurkar et al. (2023)](https://proceedings.mlr.press/v202/santurkar23a.html). The deployment experiment and bounds below are specific to the proposed model.

## Main result

Consider m autoregressive models with a common ordinal rubric, pooled by a single randomized router that does not see group membership or the prompt before choosing a model. For each of g groups, the learner sees n independent survey records, each containing a prompt, responses and a missing count. Groups are sampled independently. Each group's deployment law may differ from its training law by total variation at most δ. The criterion is the maximum group mean of the record-wise worst-completion normalized Wasserstein-1 distance.

Let R = min(1, δ² + (floor(log₂ m) + floor(log₂ g))/n). For every n ≥ 1, m,g ≥ 2 and 0 ≤ δ ≤ 1, the staged theorem gives the following two guarantees.

* For every menu there is a learner whose squared positive expected excess against any fixed router is at most 600000 R. The expectation over training sets precedes the square. The learner does not know the population laws or their support.
* There is a restricted stochastic three-token menu on which every learner suffers squared expected excess at least R/2097152 against some comparator in some admissible world, even without missing responses. A separate two-model result isolates the group cost.

The constants are conservative. The rate concerns excess over a shared comparator, so it does not imply low absolute disagreement or demographic parity. The proof covers the specific rational, finite-support population model proposed in the linked PR.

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

Groups.groupDominant combines this with the shift construction for arbitrary menu sizes m when floor(log₂ m) ≤ L or the target rate is at most 2δ².

## A hidden informative model

Menus.fullLower covers the entire joint lower-bound claim of the proposed statement. The new case has at least four models. A prompt is an m-bit string. Model j looks at bit j and selects one of the two stochastic three-token decoders. Write σⱼ for the corresponding ±1 sign. The model's two cumulative probabilities are 1/4 + σⱼ/8 and 3/4 + σⱼ/8.

In world i, one group receives prompts with density 1 + eσᵢ relative to uniform and its survey grade is always 0. Every other group sees uniform prompts and grade 1. All responses are observed. Source and future coincide. Orthogonality on the binary cube makes the first group's risk exactly 1/2 − ewᵢ/8, where wᵢ is the router weight on model i. Every other group has risk 1/4. Selecting model i is optimal.

For the common reference experiment, replace the biased prompts by uniform ones. Some index i has expected weight at most 1/m under this experiment. The second moment of its likelihood ratio is (1+e²)ⁿ since only the n observations from one group change. For any weight W in [0,1], the inequality mLW ≤ L² + m²W/4 follows by completing the square. Menus.compareDraw integrates this bound over the actual sampling recursion. For the bias chosen by Groups.chooseBias with m in place of g, (1+e²)ⁿ ≤ m/2. Hence the expected weight on model i in world i is at most 3/4, giving expected excess at least e/32.

Combining the three regimes gives a lower bound on squared expected excess of

    min(1, δ² + (floor(log₂ m) + floor(log₂ g))/n) / 2097152.

This holds for every n ≥ 1, m,g ≥ 2 and 0 ≤ δ ≤ 1 under the restricted decoder assumptions. The code was checked locally with Lean 4.36.0 against the population statement under review in [PR #1435](https://github.com/BoundlessResearch/OpenProblems/pull/1435).

## Ingredients for a uniform upper bound

For a given router, fix a worst completion of a survey record. At each ordinal cut take the sign of the difference between the router CDF and that completion's CDF. Score each model by averaging its signed CDF differences against the same completion. These scores lie in [−1,1]. Their weighted mean at the current router equals the robust loss. Under every competing router the weighted mean is a lower bound on its robust loss. Learn.batchSupport proves this also for any mixture over groups. Learn.lossConvex proves that averaging routers cannot cost more than averaging their losses on the same record.

Learn.regret is a separate pathwise guarantee for n rounds of m-expert gains in [−1,1]. Put K = (n+1)(floor(log₂ m)+1). Start every score Sᵢ at zero. Play the distribution proportional to (1 + Sᵢ/K)^(K−1), observe gains z, then add η times each expert's gain above the played average minus 18η² to its score. For 0 < η ≤ 1/32 all bases remain positive. The sum of their K-th powers never exceeds m because the weighted excess gains cancel and the quadratic correction absorbs the remainder. Each final score is at most floor(log₂ m)+1. Consequently, for any fixed comparator distribution,

    η (comparator gain − played gain) ≤ floor(log₂ m) + 1 + 18nη².

All operations in this update are rational. The supporting score in the Lean proof uses classical choice to select among valid scores.

## From online decisions to population risk

Reorganize the records into n rounds, one independent observation from each group per round. Learn.permute and Learn.scheduleStep justify this transformation of the original grouped sampling recursion. Reordering preserves the order of records within each group. Both decisions for a round depend only on earlier rounds.

The first decision is a router. Its expert gains are the negatives of the supporting scores aggregated with the current group weights. The second decision selects group weights. Its gains are the observed group losses of the current router. Return the average router. A third instance enters only the proof. Its gains are the differences between conditional population losses and observed losses of the current router, one per group. Its decisions use the source law and never enter the learner.

Learn.trajectory adds the three score inequalities. The router comparison controls the observed weighted loss, the group comparison controls each observed group total, and the third comparison replaces each such total by its population counterpart. Loss convexity permits averaging the routers. The remaining random total is common to all comparison groups, so the maximum can be taken before the expectation.

At each round this random total increases by the comparator's observed loss weighted by the second decision plus the third decision's weighted difference between population and observed losses. Conditional on past rounds, the second term has mean zero and the first has mean at most the comparator's worst source-group risk. Learn.billMean proves this directly under the sampling recursion. Thus Learn.sourceUpper bounds ηn times the expected source excess by

    floor(log₂ m) + 1 + 2(floor(log₂ g) + 1) + 54nη².

Write L = floor(log₂ m) + floor(log₂ g). When R < 1 choose the least positive integer t with n ≤ t²L and use η = 1/(32t). Then t²L ≤ 4n. Applying the transfer bound gives deployment excess at most 520/t + 2δ. Squaring the positive part yields the stated upper bound. For R = 1 the unit range of the loss suffices.

## Verification

Run Lean 4.36.0 on Full.lean. The target is identical to the staged Statement.lean at 8670bc7d. The independent local check of the import-based submission used that same staged file as the target module. BR.solution depends only on propext, Classical.choice and Quot.sound. Official target promotion and comparator verification remain pending.
