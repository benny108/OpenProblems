# Exact rollback placement under ordered replay

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted with the derivation, implementation and Lean proof.

Results for [CS-A-ARCH-0043](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0043), motivated by [GGUFlash](https://arxiv.org/abs/2612.48743). No device measurements. We charge every snapshot including the root and reveal the endpoint after all writes. Recovery starts from an ancestor and evaluates the original suffix in order. This suffices for bit identity by induction on the suffix, with no reassociation.

## Verification

[RollbackFull.lean](RollbackFull.lean) is self-contained apart from Mathlib. It includes the proposed [statement](https://github.com/BoundlessResearch/OpenProblems/pull/3365) at a4486c57 and the full BR.solution proof. Checked locally with Lean 4.36.0. The proposed conventions are under review. The four entry points are fixedAnswer, chainAnswer, treeAnswer and geometricAnswer.

For a fixed device the inclusion-exclusion proof counts all legal placements. For each collection of requests to miss, discard all snapshots capable of meeting any selected deadline. If the root is discarded the count vanishes. Otherwise choose up to M−1 of the remaining nonroot snapshots, then alternate signs by the size of the selected request set.

The lower-bound device maintains a finite trie. A token follows its labeled edge or enters an absorbing state. Two extra labels collapse toward that state in one and two steps, witnessing noninjectivity and nonassociativity without creating shortcuts between trie nodes. For any valid endpoint, reaching it requires a checkpoint on its ancestor chain and the exact intervening token sequence. The same device handles all leaf prices and thresholds.

## Linear frontier

Each stored position covers at most R+1 endpoints within R steps. For K+1 endpoints this requires K < M(R+1). Conversely take every (R+1)-st position starting at zero through K. The quotient and remainder give the checkpoint and replay length. Thus the least radius is floor(K/M), proved in Frontier.lean. With R = max(1, floor(log₂ K)), exactly floor(K/(R+1))+1 slots suffice, a sublinear budget as K grows.

There is an important quantifier distinction. For an arbitrary fixed update, exact snapshots may coincide. On labels 0,1,2 encoded as distinct floating-point words take Φ(s,x)=f(s) for f=(0,0,1). This is noninjective and nonassociative since f(f(2)) differs from f(2). Starting at 0 the root alone always suffices with zero calls. Conversely on labels 0 through K+1 let Φ(s,x)=min(s+1,K+1), starting at zero. This saturating noninjective nonassociative map requires exactly i-c evaluations from checkpoint c to reach i≤K, even with arbitrary token choices. Labels can use multiple words. This witnesses the worst case for individual calls, without assuming an oracle for shortcut folds.

## Geometric law

For endpoints 0 through K put N=K+1, Q(b)=Σ_{i<b}q^i and P(b)=Σ_{i<b} i q^i. The unnormalized cost of segment [a,b) is
P(b)-P(a)-a(Q(b)-Q(a)). Hence the optimal t-segment value at b is

    D_t(b) = P(b) + min_{t-1≤a<b} [D_{t-1}(a)-P(a)+aQ(a)-aQ(b)].

Only D_0(0) is finite in row zero, with value zero. Splitting at the last checkpoint gives both directions by induction. Minimize D_t(N)/Q(N)+λt over 1≤t≤M and trace parents. The queue stores lines of decreasing slope -a. Remove a middle line whenever its left intersection is no earlier than its right intersection. Once the next line wins at Q(b), it wins for every later query. Each line enters and leaves at most once per row, giving O(MK) rational operations and O(MK) space including parents. This is an algorithmic characterization, not a closed-form placement.

## Tree

For a known rooted tree and hidden leaf v, the clairvoyant optimum d(v) is λ+depth(v) for M=1 and λ+min(λ,depth(v)) otherwise. A second write can store v itself. To test a competitive ratio r at t charged writes, leaf v needs a checkpoint among its last floor(r d(v)-tλ) edges, inclusive of v. Reject negative radii and discard paths already hit by the root. For absolute worst cost replace d(v) by 1.

Process the remaining paths by decreasing depth of their top endpoint. For each uncovered path select its top. Any solution must hit that path at some point x. Every remaining path containing x also contains the selected top, since its own top is an ancestor of x at no greater depth. Exchanging x for the selected top preserves feasibility. Induction proves minimal cardinality. Binary search the sorted candidates (tλ+j)/d(v) for 0≤j≤depth(v), then minimize over t. Charging t even if fewer writes are used is safe because every optimal plan is tested at its actual count.

This compares a static plan to an offline writer knowing the accepted leaf. With the tree known and no feedback before writes finish, a deterministic online writer can execute the same plan during traversal and any such writer induces a static set. Their optimal worst costs coincide. Unknown topology or intermediate acceptance signals require a different information model.

Run python3 test_rollback.py for exhaustive comparisons against all feasible placements on small instances, including all parent-before-child arrays through six vertices.

## Fixed devices and exact geometric optima

Geometric.lean includes the candidate statement from PR #3365 followed by a proof of its Geometric conjunct. For each legal C and endpoint v there is a feasible root program of length |v|. The least feasible length equals the sum over 0 ≤ r < |v| of the indicators that C misses every snapshot capable of producing v in at most r instructions. This also allows coincident states and exact block instructions. Summing these finite expressions with geometric weights gives an intercept I(C). At write fee λ retain C precisely when for each legal B,

    I(C) − I(B) ≤ λ Z (|B| − |C|),    Z = Σ_{i=0}^K q^i.

The proof shows nonemptiness and equality with all optimal placements, including ties, by constructing a minimum-length recovery for each endpoint. This finite formula can enumerate exponentially many subsets. The faster queue implementation above applies specifically to ordered replay. The earlier Geometric.lean snapshot predates the one-step correction at K=1. Use RollbackFull.lean for the current statement and all four proofs.

## Linear-space tree implementation

Run `python3 test_linear.py` to check `tree_linear.tree` against exhaustive placement on 5,238 inputs and against the path-based routine on 600 more. The function takes the same arguments as `rollback.tree` and returns an exact rational objective and a placement.

For a fixed score threshold and charged count t, a leaf has a minimum acceptable checkpoint depth. Reject a negative residual time and clamp negative required depths to zero. Traverse the parent array in reverse. Each subtree passes up the greatest required depth of its unserved leaves, or zero if none need a nonroot write. When this depth equals the current depth, place a checkpoint here and pass up zero. Otherwise propagate that maximum to the parent.

Every selected nonroot checkpoint has a witness leaf whose window ends at it. All propagated requirements at that node are served. A later witness from above cannot descend through this selected subtree, since the node cleared all pending requests. Witnesses in unrelated branches also have disjoint windows. Thus the number of writes is minimal by the disjoint-window bound. The mandatory root handles every remaining leaf. A fixed-count feasibility check uses O(N) integer operations and O(N) space without enumerating leaf paths.

For fee a/b, each outcome has score (at + br)/s, where r is replay length. In absolute mode s=b. In competitive mode s is b times the leaf-aware optimum. Put D=max s and G=D²+1. Search integer thresholds z/G, trying at most M counts per threshold. The root-only upper bound is H grid units. This costs O(N M log(H+1)) integer operations and O(N) space, excluding integer bit costs. An accepted plan that uses fewer writes than charged remains feasible, and every plan is considered at its actual count. The first feasible grid interval contains both the optimum and the returned plan's actual score. Grid.lean proves that two scores in this half-open interval must coincide by cross multiplication. The final traversal evaluates the witness directly, so the returned score is never rounded. This Lean lemma covers the grid argument. The Python implementation was checked by the tests above.
