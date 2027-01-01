# Offline caching by scaled interval circulations

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial work on [CS-A-ARCH-0021](https://boundlessresearch.github.io/OpenProblems/brief/CS-A-ARCH-0021.txt), [statement PR](https://github.com/BoundlessResearch/OpenProblems/pull/3353). See [Folwarczný and Sgall, Question 1.3](https://arxiv.org/abs/1506.07905) and the flow relaxation in [Practical Bounds on Optimal Caching with Variable Object Sizes](https://www.cs.cmu.edu/~dberger1/pdf/2018PracticalBound_SIGMETRICS.pdf). The comparison here uses our own unit-scale forced-service formulation with weighted faults. It does not reproduce the published FOO implementation.

## Interface and model

Use Python 3.9+ and NetworkX (tested with 3.2.1). Call schedule(pages,requests,K) in cache.py with integer (size,cost) pairs and zero-based requests. Output is feasible cost, a cost lower bound, the cache at every service and the node count. An empty cache starts the trace. Evict before loading. The requested page must fit even on a miss. Costs can be zero. Use depth=None for exact search on short traces. The default depth zero uses no branching.

Charge every request initially. A hit at time b saves its cost and requires retaining its page strictly between the preceding request at a−1 and b. Reserve requested-page size at every time t, leaving capacity K−size(request[t]). Selecting the job [a,b) consumes the page size at those times. Conversely every feasible subset gives a legal schedule by keeping exactly those interiors plus the requested page. Adjacent repeats are free savings. Zero-value intervals can be discarded.

## Bounds and parameterized exactness

For each scale d in {1} plus the remaining sizes and original modal size, round both job sizes and residual capacities down after division by d. A feasible selection remains feasible because the sum of floors is no larger than the floor of the sum. Credit zero-rounded jobs in full for the bound. For a rounded demand z>0 make a backward arc b to a of capacity z and cost −c/z. Each forward unit time arc has the rounded residual capacity and zero cost. Clear denominators by a common multiple. Conservation across each prefix forces its forward flow to equal the total backward flow crossing that cut. Thus every feasible selection yields a circulation, and fractional retention can only increase attainable savings. Floor the relaxed savings and minimize across scales. Use full-flow jobs that fit the original capacities for a feasible plan. Keep the best plan across scales separately.

Branch on a job whose size differs from the most frequent initial eligible job size. Inclusion reserves its exact capacity and exclusion removes it. Combining children takes the larger savings upper bound and larger feasible savings. With r exceptional jobs there are at most 2^(r+1)−1 nodes. When all jobs share size d the scale-d arcs have unit capacity. Integral min-cost circulation then chooses whole jobs, and the rounded capacity is exactly equivalent. This gives an exact fixed-parameter algorithm in r using a polynomial-time min-cost flow solver, including polynomial time for r=O(log input length). Clearing denominators costs polynomial bit length. The implementation uses NetworkX network simplex, for which this implementation claims no polynomial worst-case runtime. Cache379.lean checks the rounding inequality, homogeneous capacity equivalence and a sufficient cost comparison. The graph reduction and search proof are informal.

## Reproduction

Run python3 test_cache.py. An independent recursion enumerates resident sets after each request. The 2,589 cases include all three-page traces of length six for three capacities with one size/cost table, 400 seeded traces, one large-integer example and the empty trace. With no branching the single-scale comparison certified 2,465 optima and the multiscale version certified 2,497. The latter improved feasible cost on 36 cases and the cost lower bound on 11. The maximum positive-cost ratio of feasible cost to lower bound was 7/5. Complete search matched every oracle, with at most 39 nodes observed. The tests check the service trace and replay fault charges. These finite checks do not imply a uniform approximation below four.

## Residual cover with integral slack

Call schedule(pages,requests,K,hybrid=True). The additional subroutine
uses the interval local-ratio idea of [Bar-Noy et al., A Unified Approach
to Approximating Resource Allocation and Scheduling](https://csaws.cs.technion.ac.il/~reuven/PDF/bar_noy.pdf).
The four-factor approach is prior work. We keep the integral slack in
the witness argument and combine a per-pivot certificate with the
circulation bounds.

Divide eligible interval sizes by their gcd and floor residual capacities
in the same units. This is exact for whole-interval decisions. Let M be
the largest resulting size. For a nonempty job set the algorithm has
cost at most (4−2/M) OPT. One can also use the maximum page size divided
by the gcd of all page sizes, a possibly weaker parameter. This yields
a uniform improvement on every class with a fixed bound on M, not over
unrestricted input sizes. An empty job set is exact.

**Cover formulation.** Starting with all eligible intervals retained,
omit intervals to relieve overload at each time. The objective is the
sum of omitted costs plus unavoidable faults. Repeatedly choose a row t
of largest positive residual overload D. Charge each still available
interval j through t at rate min(D,s_j), using scaled sizes. Increase the
price by the minimum remaining cost divided by rate, and tentatively
omit one newly tight interval. Remove its full size from the overloads
it crosses. Ties can have zero price. Once feasible, scan tentative
omissions backwards, reinstating each interval if feasible.

**Lower certificate.** At each pivot every feasible omission set must
provide at least D through the pivot among still available intervals,
even after crediting all earlier tentative omissions. Capping each
size at D preserves this inequality. Summing price times D gives a lower
bound since cumulative charges never exceed any interval's omission cost.
Round this lower bound up for integer costs. Every permanently omitted
interval is tight, so summing its charges recovers its exact cost.

**Two-sided witness bound.** Fix a pivot and consider the permanently
omitted intervals charged there. Each failed reinstatement has a witness
row where reinstatement would have violated capacity. Partition the
intervals according to whether this witness is at or left of t, or right
of t. Take the farthest witness in either nonempty group. All other
intervals in that group also cross this row because their spans contain
t and their own, nearer witnesses. When the farthest interval was tested,
all earlier-than-pivot omissions were still out, as were all other
permanently omitted intervals. Thus the other group members together
remove strictly less than the pivot-time overload at the witness, at
most D−1 by integrality. The farthest interval contributes at most
m=min(D,largest available size through t). The two groups together
charge at most 2(D−1+m), also capped by the sum of all live rates.
Since m≤min(M,D), this is at most (4−2/M)D. Multiplying by prices and
summing proves the bound. Unavoidable costs can only improve the ratio.
Cover380.lean checks the integral arithmetic, not the interval geometry.
The cover pass has at most one pivot per job. Rational price denominators
divide a product of the successive selected rates, with polynomial bit
length. The pass alone needs no flow solver.

**Checks.** Run python3 test_eviction.py. The hybrid certified 2,582 of
the original 2,589 cases without branching, up from 2,497. It lowered
feasible costs in 17 cases and raised lower bounds in 85. On two traces
repeating (0,1,2) 125 times, the original bounds [185,1889] and [235,1465]
became [1889,1889] and [1465,1465]. The independent resident-set oracle
confirmed both. These examples improve certification, not feasible cost.
