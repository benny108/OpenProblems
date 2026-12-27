# CS-H-CI-0098 · How many expert labels suffice for a matched audit?

Bin Huang (@benny108), assisted by OpenAI Codex with design, Lean and writing.

Following the methodological route suggested in #253, consider a prospective evaluation of binary confounder judgments motivated by [Huntington-Klein and Murray](https://arxiv.org/abs/2412.10635). Freeze all decisions for each candidate across assistant vs automated use and two meaning-preserving prompts. Score each decision against both a proxy and a single shared expert key per candidate. Use the same candidate pool and equal weights.

For each candidate let c be the four proxy correctness bits. Changing its key changes these scores by d = 1 − 2c. For a panel of integer contrasts W, record the vector v = Wd, with unused coordinates zero. For example take rows (1,1,1,1), (−1,−1,1,1), (−1,1,−1,1), (1,−1,−1,1) in role-major order. The sum over incorrect keys gives the scoring-key shift and its interactions with role, prompt and their interaction. Together with known proxy contrasts this recovers both scoring panels. Dropping rows can reduce audit cost.

Assume exactly k of n keys disagree, with the count supplied independently and every placement possible. An audit reveals one candidate's expert key. For 0 < k < n, the minimum worst-case number of adaptive audits for exact recovery is **n minus the largest multiplicity of an identical vector**. At k = 0 or n no audits are needed. For example with multiplicities 6, 3, 1 and k = 2 the exact budget is four. Obtaining k may itself require costly adjudication.

Leave the largest class untouched. The remaining disagreement count determines its total shift. Conversely, with an interior count two distinct remaining vectors can exchange a disagreement while all other choices stay fixed. A reviewer can keep the count interior until only two items remain. Thus adaptive choice cannot improve the worst case.

SharedAudit.sharp proves the interior result for arbitrary lists of integer vectors. Feasible enumerates possible residual sums. can permits early stopping and arbitrary next queries with all feasible replies. Previously audited contributions are known translations. The design interpretation and numerical example are external to Lean. Checked with Lean 4.36.0 and tools/br_github.py check.

This addresses scoring disagreement under a shared key. It does not identify internal knowledge, reasoning or corpus priors, or resolve the empirical conflict between studies.

## What if the disagreement count is uncertain?

SharedAudit.adjacent allows an arbitrary set P of possible counts. If it contains k and k+1 for some 0 ≤ k < n and all placements are allowed, the exact worst-case budget becomes the number of nonzero change vectors. This includes every non-singleton integer interval. In particular, when all four rows above are requested, every vector is nonzero because the rows are orthogonal and d has entries ±1. The 6, 3, 1 example now requires all ten audits when either two or three errors are possible.

For any remaining nonzero vector, place k disagreements among the other items. Toggling that one label gives another admissible world with a different answer. After a query, an adversary can retain two adjacent feasible residual counts whenever at least one item remains. Answer “correct” if both counts still fit, otherwise answer “incorrect” and subtract one from each. This gives the lower bound. Reading all nonzero items attains it. The conclusion concerns exact worst-case recovery, without a distributional assumption or an allowance for approximate answers.

## Disconnected count sets

Let d be the minimum positive spacing between allowed counts. Suppose there is at least one allowed count strictly between 0 and n. Suppose also that for some closest pair k, k+d, no k-item sum equals any (k+d)-item sum. With m the largest multiplicity of an identical change vector, **the exact worst-case budget is max(n−m, n−d+1)** (SharedAudit.gapSharp).

The first term follows by restricting the strategy to a fixed interior count. For the second, an adversary keeps the closest pair feasible by answering “correct” when the larger count still fits, otherwise “incorrect”. Until fewer than d items remain, the two outcomes are distinguishable in the requested scores but compatible with the same query history. Conversely, leave min(m,d−1) members of one class. At most one residual count fits, and placement within that class cannot change the answer.

For odd d, one coordinate taking only ±1 suffices by parity (SharedAudit.oddGap). For the full four-row panel one may equivalently work directly with the four raw correctness shifts, since the contrast matrix is invertible. For the 6, 3, 1 example with possible totals {2,5}, this yields max(4,8) = 8 audits. For a reduced panel, separation matters. With vectors (1,0,0,0) in a scalar audit and totals {0,2}, reading just the first item suffices, whereas the spacing term alone would predict three. Here two zero items can cancel the distinction between totals. The examples and coordinate transformation are explanatory calculations. Lean certifies the general budget equivalence and parity criterion.

## Full matched panel and endpoint cases

[Full.lean](Full.lean) is a self-contained local proof of the [statement in PR #1448](https://github.com/BoundlessResearch/OpenProblems/pull/1448). It uses binary decisions from all 32 settings. The earlier [SharedAudit.lean](SharedAudit.lean) concerns arbitrary vectors and should be checked separately.

Every full-panel correction has value +1 or −1 in the baseline coordinate. This removes the earlier separation hypothesis even for even spacings. In a zero-query state, any feasible interior count forces uniform remaining vectors by exchange. Their nonzero baseline then distinguishes different counts. If two feasible counts remain under a zero-query strategy, they must be the two endpoints with nonuniform remaining vectors. The induction for spacing rules out exploiting this exception after the last query. When one reply leaves just such an endpoint pair, the opposite reply permits an interior count on the same remaining items, contradicting nonuniformity. See spacing and BR.solution for the resulting exact minimax formula.

The additional theorem endpoints covers panels where no interior count is possible. If both extreme totals are possible, no queries suffice exactly when the sum of all correction vectors is zero. Otherwise any one expert label distinguishes the two worlds. A single known endpoint always needs zero queries.

Both the standalone file and a separate import of the remote PR statement were checked locally on Lean 4.36.0. The proof is supplied for reproducibility pending review of the proposed formalization.
