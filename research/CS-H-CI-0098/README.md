# CS-H-CI-0098 · How many expert labels suffice for a matched audit?

Bin Huang (@benny108), assisted by OpenAI Codex with design, Lean and writing.

Following the methodological route suggested in #253, consider a prospective evaluation of binary confounder judgments motivated by [Huntington-Klein and Murray](https://arxiv.org/abs/2412.10635). Freeze all decisions for each candidate across assistant vs automated use and two meaning-preserving prompts. Score each decision against both a proxy and a single shared expert key per candidate. Use the same candidate pool and equal weights.

For each candidate let c be the four proxy correctness bits. Changing its key changes these scores by d = 1 − 2c. For a panel of integer contrasts W, record the vector v = Wd, with unused coordinates zero. For example take rows (1,1,1,1), (−1,−1,1,1), (−1,1,−1,1), (1,−1,−1,1) in role-major order. The sum over incorrect keys gives the scoring-key shift and its interactions with role, prompt and their interaction. Together with known proxy contrasts this recovers both scoring panels. Dropping rows can reduce audit cost.

Assume exactly k of n keys disagree, with the count supplied independently and every placement possible. An audit reveals one candidate's expert key. For 0 < k < n, the minimum worst-case number of adaptive audits for exact recovery is **n minus the largest multiplicity of an identical vector**. At k = 0 or n no audits are needed. For example with multiplicities 6, 3, 1 and k = 2 the exact budget is four. Obtaining k may itself require costly adjudication.

Leave the largest class untouched. The remaining disagreement count determines its total shift. Conversely, with an interior count two distinct remaining vectors can exchange a disagreement while all other choices stay fixed. A reviewer can keep the count interior until only two items remain. Thus adaptive choice cannot improve the worst case.

SharedAudit.sharp proves the interior result for arbitrary lists of integer vectors. Feasible enumerates possible residual sums. can permits early stopping and arbitrary next queries with all feasible replies. Previously audited contributions are known translations. The design interpretation and numerical example are external to Lean. Checked with Lean 4.36.0 and tools/br_github.py check.

This addresses scoring disagreement under a shared key. It does not identify internal knowledge, reasoning or corpus priors, or resolve the empirical conflict between studies.
