# Strict speedup tests for asynchronous placements

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial result for [CS-A-ARCH-0044](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0044), motivated by [the cited asynchronous simulation paper](https://arxiv.org/abs/2612.48624). The model below specifies the timing convention. No measured hardware timings are used.

## Static model

Take integer nonnegative task costs, nonnegative integer communication times, positive integer synaptic delays and a fixed placement on p processors. Each processor has a self arc with logical lag one and duration equal to its load. A cross arc from u to v uses the minimum synaptic delay across the ordered pair as lag and the communication time plus v's load as duration. This models completion after waiting for all required arrivals and then computing. Local dependencies are covered by serial execution. Define the static objective as the largest cycle ratio of total duration to total lag.

For any positive rational target a/b, increase every cross lag by an integer h at least zero, leaving local lags unchanged. This is a sensitivity parameter. It can represent extra guaranteed lookahead only when justified by the underlying dynamics. Allocating memory alone cannot increase synaptic delays.

## Exact test and certificate

Assign each adjusted arc of duration t and lag d the integer weight p(bt−ad)+1. All cycle ratios are strictly below a/b precisely when there is no positive-weight cycle. Indeed, a simple cycle of length k at most p with ratio below target has integer residual at most −1 and hence weight at most −p+k. Equality with the target instead produces positive weight k. General closed walks split into simple cycles.

Start phases at zero and synchronously relax each arc by maximization. After j rounds each entry equals the maximum weight of a walk of length at most j ending there, with arbitrary starting point. If all cycles are nonpositive, deleting repetitions cannot decrease weight, so p−1 rounds suffice. A change on round p therefore detects failure. Conversely a fixed vector certifies every arc by a phase difference at least its weight. Summing around a cycle certifies strict speedup. This is the standard difference-constraints argument with an integer strictness margin.

For a candidate placement, use the previous placement's exact cycle ratio as target. A local loop at or above target rules out improvement even with unlimited additional cross lookahead. Otherwise floor(maximum cross duration divided by target) suffices since every initial lag is at least one. Binary search yields the first feasible h in O(p times the arc count times log(2 + upper bound)) arithmetic operations. With h fixed at zero this directly tests a proposed imbalance without modifying delays.

Run python3 check.py. The test compares 4374 cases against independent enumeration of simple cycles. In the four-task example the 2+2 layout has ratio 8 and the 3+1 layout has ratio 3. This comparison concerns these two placements only. It does not prove optimal partitioning, a best polynomial approximation ratio, or a buffer bound for stochastic bursts.

## Machine-checked stopping rule and failure certificates

StrictCycles.lean takes incoming edges labeled by integer residuals b times duration minus a times adjusted lag. Walk accumulates residuals and length. The theorem exactTest equates negativity of all nonempty closed walks to feasibility of the phases after p−1 rounds. The theorem stop identifies feasibility with no change on the next relaxation. The theorem blocker yields a closed walk of length 1 through p with nonnegative residual whenever the final test fails. Each theorem passed the Lean axiom audit with propext, Classical.choice and Quot.sound.

The proof traces strict improvements backward. In the absence of a short blocking walk an improvement in round k forces k+1 distinct processors. A repeated processor would close a segment whose adjusted weight is positive, contradicting the integer margin. The Python function blocker tracks maximizing walks using the same synchronous recurrence and returns edge indices for the first repeated vertex. A nonpositive segment could be removed to obtain an equally good shorter walk, contradicting strict improvement. The test script verifies connectivity and the target inequality independently. The Lean result verifies the mathematical recurrence, not the Python runtime.

## Nonstationary bursts and exact no-backpressure depth

Burst.lean takes a baseline rate and phases satisfying one affine upper bound per static arc. For rational times, scale to integers. Static phases from StrictCycles can be used by multiplying all durations and the target by the common denominator times the processor count. An arc ending at logical step t incurs an additional signed destination workload. Budget increments dominate all positive excesses at that step. Positive delays make the visited destination times strictly increasing, so a causal path from (u,s) to (v,t) costs at most rate times (t−s), plus the phase difference, plus budget(t)−budget(s). This applies path by path without stationarity. For a finite horizon take the maximum over admissible paths including the initial conditions. For a random trace with a common baseline and a budget envelope holding with probability q, the same simultaneous bound holds with probability at least q.

The reference trace uses zero initial times and ignores messages whose consuming step lies outside the horizon. A link reserves one slot at source completion and releases it at the start of the consuming step, including transit. Even silent steps send a progress marker. Equal timestamps are batched with release and reuse allowed. A zero-length reservation occupies no slot. The largest prefix sum of signed reservations is necessary and sufficient to reproduce the unbounded schedule without backpressure. Take the maximum over links for a uniform depth. For a finite scenario law the smallest depth covering a prescribed probability is the weighted quantile of those maxima. Burst.capacity, combine and quantile formalize the event-stream calculation. The trace-to-event conversion is checked separately in Python.

No such capacity can remove waiting for genuinely late inputs. With one lag-one link, positive transit time and a zero-work receiver, the receiver must wait even with infinite storage. Nor is a horizon-independent size guaranteed. With one lag-one link, zero latency and service times one and two, the producer finishes step t at t+1 and the receiver starts step t at 2t (zero-based). At time H−1 there are H−1 issued in-horizon messages and floor((H−1)/2) consumed, requiring unbounded depth as H grows.

Run python3 check_burst.py for 3072 small schedules compared with independent recursive longest paths and direct half-open interval counts, plus 48 exact provisioning checks. General approximation complexity remains open in this work.

## Approximation depends on the occupancy convention

Assume every processor must receive a nonempty part, P is variable, the latency metric is an input in binary, and the objective is the static cycle ratio above. Unless P equals NP in the complexity-theoretic sense, no polynomial-time algorithm can guarantee a factor polynomial in the processor count alone. The threshold decision problem is strongly NP-complete. The hardness holds with unit loads, unit delays and a two-level ultrametric. This is a reduction for the stated conventions. It does not identify the best ratio when processors may be idle.

Start with strongly NP-complete 3-PARTITION, using the polynomially bounded sizes described in [Ikenmeyer, Mulmuley and Walter, p. 26](https://arxiv.org/pdf/1507.02955#page=26), following [Garey and Johnson](https://doi.org/10.1137/0204035). There are 3m items with total mB and each size strictly between B/4 and B/2. Double all sizes and the capacity so every item contains at least two vertices. Replace each item by a disjoint bidirected clique on that many unit vertices. Use exactly as many processors as vertices, grouped into m clusters each of doubled capacity. Distances are zero on the diagonal, one within a cluster and H between clusters, for integer H at least two. This is an ultrametric. The expansion is polynomial on the restricted 3-PARTITION instances.

Surjectivity forces a bijection, so every processor load equals one. Every crossing arc has a reverse arc of equal duration, and all lags equal one. A maximum-duration arc thus belongs to a two-cycle of its own duration per step. No cycle can have a larger mean. The objective is exactly two if each clique lies in one cluster, and H+1 otherwise. The first case is possible exactly when whole items fill all clusters, and each cluster must then contain three items by the strict size bounds.

Taking H=2 proves strong hardness at threshold two. For general integer inputs membership in NP follows by guessing the placement and testing for positive cycles with residual weights b times duration minus a times lag for threshold a/b. Omit the strictness margin for this non-strict test. For any proposed polynomial factor q(P), choose polynomially representable H with H+1 greater than 2q(P). A q-approximation distinguishes the two cases. On the restricted two-level family with at least one edge, even an arbitrary bijection achieves (H+1)/2, and for fixed H a strictly smaller guaranteed ratio would decide 3-PARTITION.

When idle processors are allowed, placing all vertices on one processor gives a P-approximation for nonnegative costs. Its objective is total work W, while some self arc has duration at least W/P in any placement. The hard family above relies on surjectivity, so its impossibility statement cannot be carried over. No optimality claim is made for this idle-allowed bound.

PlacementGap.lean verifies the equivalence between exact packing of vertex fibers and local placements, the lower bound in the infeasible case, and the upper and lower endpoints for the symmetric family. The cycle argument, complexity reduction and asymptotic conclusions are mathematical arguments outside Lean. Run python3 check_packing.py for 30544 distinct cluster assignments checked against the static cycle test. The exact packing search is exponential.

## Combined proof for the proposed statement

Full.lean includes the proposed formalization in [PR 3380](https://github.com/BoundlessResearch/OpenProblems/pull/3380). The connection theorem links the clique duration inequalities to actual negative residuals on closed walks by testing both directions of each arc. BR.solution combines the gap, strict test, path envelope and buffer results. The local Lean audit uses propext, Classical.choice and Quot.sound. The formal reduction assumes nonempty partitions. The general idle-allowed approximation question remains separate.

## Idle processors and ordered placement

With unused processors allowed, the nonempty-part reduction does not apply.
Idle.lean proves the load accounting inequality for integer units (scale rational
times by a common denominator). Every processor has a unit-lag loop, hence
any feasible period T satisfies W ≤ PT for total work W. Placing everything
on one processor removes cross edges and attains W, a P-approximation.

A stronger constructor takes strongly connected components in a fixed
topological order, with integer block weights. Run python3 ordered.py for
5,460 exhaustive small comparisons with monotone assignments and cycle tests.
Each processor receives a contiguous segment. All cross arcs go forward,
so the period equals the peak load regardless of latency. At a fixed cap,
greedy extends each segment as far as possible. By induction its first k
segments cover at least as long a prefix as any feasible k segments, since
dropping a prefix cannot increase the remaining cost. Binary search therefore
finds the exact ordered optimum in O(n log(W+2)) arithmetic operations for n blocks.

Let M be the largest block weight and B=(W+(P−1)M)/P. If greedy at B
started segment P+1, each of the first P segment costs plus the first job
of its successor would exceed B. Summing counts at most W+(P−1)M, a
contradiction. Thus the period is at most B. For a DAG, M is a single job
and the unrestricted optimum is at least max(W/P,M), giving factor 2−1/P.
The same factor holds if every cross latency is at least M times the
largest edge lag. Indeed splitting an SCC creates a closed processor walk
of cross arcs (contract consecutive equal processors), each of ratio at least
M. Otherwise an unsplit largest SCC forces load at least M. This argument
is on paper. Idle.lean proves only the general load inequality.

Run `python3 scc_place.py` to test the end-to-end constructor. Call
`partition(weights, edges, p)` with zero-based vertices and (u,v,lag)
triples. Iterative Kosaraju adds linear time and space before ordered packing.
The test covers every loopless digraph on 0 through 4 labeled vertices
(4,166 graphs), loads taken from the prefix of [2,0,3,1], lag 1 or 2
according to source parity, and two processors with cross latency 12.
An independent transitive closure checks the blocks. For every unrestricted
placement the strict test rejects periods below two thirds of the constructed
period, checking the 3/2 guarantee on these inputs. No runtime gain is inferred.
