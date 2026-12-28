# CS-H-CI-0107 · Query complexity for identifying a causal root

Bin Huang (@benny108), with OpenAI Codex assistance in the mathematical analysis, Lean implementation, writing and checks.

[Full.lean](Full.lean) proves the exact proposed statement in [OpenProblems #1434](https://github.com/BoundlessResearch/OpenProblems/pull/1434) at commit [7dda8c65](https://github.com/benny108/OpenProblems/blob/7dda8c656c2d99ae0d768159c73d2c4db001e3bf/formalizations/CS-H-CI-0107/Statement.lean). The final declaration is `BR.solution`. The earlier Lower.lean is an intermediate development.

## Result and scope

The graph is a known path or star with n edges, n ≥ 4. A hidden root fixes all edge directions. Each call queries one edge in one of two word orders. For every history and edge, the mean accuracy across those orders is at least 1/2 + γ, where 0 < γ ≤ 1/4. The channel can depend on the entire observed history. The strategy may use finite private randomness and must recover the root with probability at least 3/4 under every admissible channel. The budget applies to every branch.

Write L = ⌊log₂ n⌋, J = ⌊log₂ L⌋ and d = ⌊√n⌋. The intervals below bound γ² times the minimum worst-case number of calls.

| Skeleton | One batch | Two batches | Unrestricted feedback |
| --- | --- | --- | --- |
| Path | [n/128, 8n] | [d/768, 20d] | [L/4096, 64L] |
| Star | [nL/16384, 8nL] | [n(1+J)/65536, 512n(1+J)] | [n/128, 32n] |

The shared theorem uses c = 1/65536 and C = 512. Fixed presentation order cannot guarantee success at any finite budget. Under the separate benchmark of noiseless, nonadaptive vertex interventions, the exact costs are ⌊(n+1)/2⌋ for paths and one for stars.

This answers the proposed rooted-tree version of [catalogue LLM-3](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0107.json). It does not give a runtime bound for general DAG discovery or establish that a particular language model meets the margin assumption.

## Proof guide

- **Lower bounds.** Adjacent roots disagree on a single edge. An additive change-of-law inequality charges that edge under a reference root. A second-moment inequality handles logarithmic terms. The two-batch path argument changes the first-batch law to a common root within each block. The star argument uses separate thresholds for screening and confirmation.
- **Private randomization.** Upper.execute turns a pre-sampled tape of independent fair order bits into an iterated conditional expectation. Each batch is fixed before it receives its own answers. A separating query contracts a bound on the rival-to-true score ratio by a factor at most 1−γ².
- **One and two batches.** For paths, summing over distances avoids a union-bound logarithm. In two batches, the strategy searches a grid and then its selected block. The star strategy keeps candidates above a score-share threshold. The threshold bounds the number of second-batch queries even on misleading transcripts.
- **Sequential paths.** Upper.bisect tests the two edges bordering a weighted median, with endpoint indices clamped. At most half the rival score mass remains unseparated. Upper.pathDecay contracts the expected ratio sum by at least a γ²/4 fraction per pair of calls.
- **Sequential stars.** Upper.screen halves a deterministic capacity at each stage and retains accumulated scores. Upper.dropCost charges loss of the true root to the remaining rival mass. Upper.screenRate combines a sixteen-fold risk contraction with the cap reduction. The resulting geometric budget is linear in n after scaling by γ².
- **Conclusion.** Lower.sufficient obtains least winning budgets and combines both directions. Upper.solved supplies the six strategies.

Related work includes [Agarwal et al. on limited adaptivity](https://proceedings.mlr.press/v65/agarwal17c.html) and [Dereniowski, Łukasiewicz and Uznański on noisy binary search](https://arxiv.org/abs/2107.05753). These comparisons do not assert priority for the rate shapes. The catalogue also references [Imai and Nakamura on causal inference with generated text](https://arxiv.org/abs/2410.00903).

## Local verification

Lean 4.36.0 checked the standalone file and a proof importing the same staged statement in a separate local module. The repository CLI reported no errors or warnings. The axiom audit returned `'BR.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. Formalization metadata validation passed. Upstream statement review and official cloud proof verification are separate steps.
