# Improving a conditional tree verifier by exchanging target paths

Bin Huang (ORCID 0009-0003-6759-8393), assisted by OpenAI Codex.
[CS-A-ARCH-0028](https://boundlessresearch.github.io/OpenProblems/data/p/CS-A-ARCH-0028.json)
uses the mixed Greedy law of [UniVer, Appendix C](https://arxiv.org/abs/2605.04543v2).
The numerical optimum and gap are from that paper. Here we give an exchange
procedure and a general batch guarantee.

## Exact two-tree correction

Measure masses in hundredths. The two b-trees of Appendix C have rows
T1 = (a:15, ba:1, bb:1, bc:8) and T2 = (a:15, bc:10).
Here a denotes the whole cylinder. Its suffix follows the target law.
The c-trees are left untouched. Transfer 8 units of bc from T1 to T2
and 8 units of a in reverse. Both tree masses and every path mass stay
fixed. Only bc gains one accepted token. The expectation rises from
33/25 to 7/5, the upper bound since a stops after one token and all
other paths stop by two. This is an explicit reassignment realizing the
paper's optimum. It needs no extra target queries at verification time:
route T1 to a, ba, bb with weights 23,1,1 and T2 to a, bc with weights
7,18. Use the source conditional verifier for c-trees. The table is
specific to the given probabilities. For a full path after a, query p(.|a)
only when that suffix is requested.

## General random-slot construction

At one fixed context, place the actual mixed Greedy tree in an independent
uniform slot of M rows. Draw M-1 independent trees from exactly the same
law. Run the lossless baseline independently on every tree, including
the real one. Extend each baseline output to a target trajectory of
horizon H, following the baseline's residual rule at rejection and the
target conditionals thereafter. Maximize the sum of accepted lengths by
permuting the M trajectories among the trees. Break ties independently
of the hidden slot. Return its assigned trajectory and stop acceptance
at its first missing prefix.

The completed pairs are iid, so even given them the hidden slot is uniform.
A permutation preserves the entire empirical path law, hence the target
law and every prefix marginal after averaging. Identity is feasible, so
each batch weakly improves on baseline total reward. A strict improvement
occurs whenever a profitable swap has positive probability.

## Comparison with global optimum

For analysis, draw an optimal reference path for each tree independently
conditional on that tree. The baseline and reference sequences each have
iid target marginals but can be correlated within a row. Group paths by
their vector of rewards on all positive-mass trees. Write p_j for the
probability of each class and K for the number of positive classes.
The count difference in class j has mean zero and variance at most 2M p_j:
each row contributes a difference of two indicators whose product is
nonnegative. Keep as many reference classes in place as possible by
permuting baseline paths. At most half the sum of absolute count
differences must change class, each losing at most H. Thus optimal
assignment loses in expectation at most

    H / sqrt(2M) * sum_j sqrt(p_j) ≤ H sqrt(K/(2M))

per row against global OT, by Cauchy–Schwarz. K is bounded by one plus
the number of distinct nonempty nodes across the support: the deepest
prefix in that union determines all rewards. No support enumeration is
required to run the algorithm. K can be large, so this is a convergence
guarantee, not a uniform practical latency claim.

## Access and cost

Query baseline target distributions at its usual draft prefixes in each
row. After the first rejection or leaf, extend the emitted sequence only
while it remains a prefix in the union of sampled trees and depth is below
H. Query the target conditional at each such emitted prefix, caching by
prefix across rows. Once outside the union no assignment score depends
on the remaining suffix. Defer it until the winning path is selected,
then draw from the target conditional at each missing suffix prefix if
full output is required. This is equivalent to integrating out unused
suffix randomness. With S nodes per tree this requires at most MS
distinct union queries plus H deferred calls. No target queries over
the full support of possible trees are required.

Trie traversal costs O(M²H) for the reward matrix. Standard dense assignment
costs O(M³) time and O(M²) space. For M=2 one comparison suffices.
The small-instance reference in exchange.py instead uses subset dynamic
programming and materialized prefixes. Run python3 exchange.py to verify
the rectangle, both marginals, and 2,401 four-path assignment instances
against exhaustive permutations. This code is a combinatorial oracle,
not a model benchmark.

## Polynomial assignment implementation

[solver.py](solver.py) implements Hungarian assignment on integer rewards.
At a fixed context call `verify(observed, draw_tree, baseline, size)`.
The actual tree must be sampled from the same law as draw_tree(rng).
Use prefix-closed sets of token tuples and make baseline(tree, rng)
return the complete trajectory from a lossless conditional verifier.
The wrapper uses full trajectories, so its extra continuation work can
reach MH next-token draws. The deferred-suffix optimization described
above is implemented separately in lazy.py.

For trees supplied as explicit sets of prefixes, building tries takes
O(MSH) time, followed by O(M²H) scoring and O(M³) assignment. The solver
checks that each row and column receives exactly one match and that the
dual row and column potentials dominate every reward with equality on
all selected edges. This certifies optimality on the realized batch.
The population comparison is a separate argument in [PR 3360](https://github.com/BoundlessResearch/OpenProblems/pull/3360).

Run `python3 check_solver.py` for 2,401 comparisons against the subset
oracle and 512 binary matrices. Exact enumeration of two independent
baseline rows on the Appendix C table gives 333/250 = 1.332 versus
33/25 = 1.32, preserving both marginals. The gain is 0.08 × 0.15
from pairing T1's missed bc with T2's a in either order and choosing
a uniform slot. The table-specific rectangle correction above reaches
1.40 by transferring all the available mass directly. These are two
different algorithms. No latency measurements are inferred.

## Optimistic assignment with deferred continuations

Use `lazy.verify_lazy(observed, draw_tree, seed, target, size, horizon)`.
The seed callback must include any residual rejection draw and may stop
only once the remaining conditional trajectory follows the target law.
A prefix truncated before this condition holds can bias the result.
The target callback maps a prefix to a sampler for the fixed context.
Only distributions are cached. Each random draw must be fresh.

Each matrix entry has a lower value from the revealed prefix. If the
prefix is still in the row tree, its deepest descendant depth gives
an upper value. Otherwise the lower value is final by prefix closure.
Solve the optimistic matrix and reveal one more token only in columns
with a gap on their assigned edge. If there are none, the selected
permutation attains the optimistic optimum for every possible completion.
[Lazy397.lean](Lazy397.lean) proves this implication from the entry
bounds and dual certificate. It does not formalize the Python trie.

Think of full paths as drawn in advance and revealed only on demand.
The hidden row is never used during matching. Uniform selection therefore
preserves the empirical path law even if the tie-breaking permutation
differs from full assignment. Only the selected suffix is completed.
Every preselection continuation query is at a nonleaf in the sampled
union. Distinct target calls for this stage are bounded by the number of
such prefixes, plus at most H calls for completion. Baseline seed calls
are separate. At most MH additional tokens can be revealed across all
columns. There are at most MH+1 assignment solves, each cubic, so saved
queries can cost extra CPU work. No general speedup is asserted.

Run `python3 check_lazy.py` for 1,024 exhaustive comparisons of full
scores and partial observations on a pair of binary trees, plus tests of
cache reuse, independent draws and final completion.
