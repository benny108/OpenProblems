# Split-KV scheduling by height and fan-in
Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial result for [CS-A-ARCH-0053](https://boundlessresearch.github.io/OpenProblems/brief/CS-A-ARCH-0053.txt).
We study synchronous waves sorted by decreasing duration and the maximum reduction barrier. No GPU measurements. This does not address dynamic list scheduling, exact complexity or minimum probe count.

For fixed splits, sorting minimizes the sum of wave maxima. The j-th largest wave maximum must be at least the duration ranked (j−1)W+1 since j−1 waves hold at most (j−1)W blocks. Sorting attains every threshold. The implementation counts these ranks by duration bins without expanding blocks.

## Sharp zero-profiling result
Write N for total tiles, B for batch size and S for the sum of lengths at ranks 1, W+1, ... in descending order. The unique hardware-independent policy with finite worst-case ratio is no splitting, even allowing randomization in expected cost. Any positive probability of splitting incurs unbounded expected cost relative to no splitting as the reduction slope tends to infinity. No splitting costs α ceil(B/W)+β S. Every plan costs at least α ceil(B/W)+β ceil(N/W) since the sum of all block tile counts is at least N and each wave covers at most W times its maximum. The sharp ratio is S/ceil(N/W): take β tending to infinity with other coefficients fixed and split every sequence into unit tiles. The universal ratio W follows from S≤N and is attained as a supremum for one length W.

## A constructive (2+2/p)-approximation with known rational coefficients
For positive integer precision p enumerate heights starting at 1 and adding ceil(height/p) until reaching the longest length. For each threshold retain all choices ceil(L/h) from grid heights h up to the threshold. Enumerate a common split cap from the union of the choices. For each sequence take the eligible choice minimizing total block work, subject to that cap. Evaluate actual sorted waves and retain the best plan including no splitting.

For any optimal split k with tile height t=ceil(L/k), round t up to the first grid height h≥t. The previous grid point is at most t−1 so h≤(1+1/p)t. Then ceil(L/h)≤k and its block height is at most h. Consider the threshold equal to the largest such h and cap equal to the largest rounded split count. The reduction cannot increase. Total work is at most (1+1/p) times optimal-plan work by per-sequence minimization, and maximum block time is at most (1+1/p) times the optimal peak. All wave maxima except the first are each bounded by the average duration in the preceding full wave. Thus attention time is at most peak plus work/W, at most 2(1+1/p) times optimal attention time. Adding reduction preserves the factor. The grid has O(1+p log(max L)) levels, giving polynomial complexity in input bits and p.

Run python3 test_waves.py. Across 3344 synthetic parameter cases with up to four sequences of lengths 1–6, four slot counts and four coefficient tuples, 3037 plans were optimal and 753 beat no splitting. Worst observed ratio was 142/115 at p=8. These are exact cost-model comparisons only.

## A prefix-capacity approximation scheme for fixed wave capacity

Use clipped.profile_schedule(lengths,w,params,depth=d,precision=p).
The synchronous sorted-wave model and maximum reduction charge are as above.
For d,p positive integers the guarantee is (1+1/d)(1+1/p). For fixed W
this gives a PTAS by taking d=p=ceil(3/ε) for 0<ε≤1. The dependence on
numeric W is pseudopolynomial for fixed d,p. This is not a PTAS claim
for unrestricted binary-encoded W.

Enumerate nonincreasing lists of d grid heights, padding with dummy zeros
when needed. Convert positive heights to block durations and zero to zero.
Write H_j for these durations and C=H_d. For each split cap from the
union of candidate counts, allow a sequence any grid-generated split
not exceeding the cap or the first duration bound. For each j from 2
through d at most (j−1)W blocks may exceed H_j. These cumulative counts
are the DP state. Update one sequence at a time, adding its full split
count to each applicable coordinate. For each state retain a plan of
minimum clipped work, charging k min(t,C) for k blocks of duration t.
The state suffices because all remaining costs and count increments are
additive. Evaluate the best clipped plan at its actual cost and retain
the best actual schedule across profiles. With G grid points there are
at most (G+1)^d profiles, BG caps, and at most (1+dW)^(d−1) states per
layer with at most G transitions each. G is O(1+p log(max L)).

Proof. Round each optimal block height up to the grid as above. Use the
resulting reduced split counts, charging the rounded heights even when
actual blocks are shorter. Deleting excess copies and increasing each
duration by at most a factor 1+1/p increases no sorted rank beyond this
factor, so this reference attention time R is at most (1+1/p) OPT_attn.
Its maximum split count does not increase. Consider the guess of its
first d wave maxima and its maximum split count. It is feasible with
actual durations. Therefore DP clipped work divided by W is at most
the reference sum of clipped wave maxima, even for a partial last wave.
The candidate's excess above C summed over wave maxima is bounded by
the reference excess because the first d ranks are bounded and later
waves have no excess. Together these two charges are at most R.

For clipped blocks the first wave costs at most C. Each subsequent
maximum is at most the preceding wave's average. Thus actual candidate
attention costs at most R+C. Since dC≤R this proves the ratio, including
the case C=0. The cap ensures no increase in reduction cost. Clip374.lean
checks the telescoping and ratio inequalities, not the complete DP proof.

With precision=None all integer heights are enumerated, eliminating the
1+1/p factor at a cost polynomial in the numeric maximum length for
fixed d,W. Run python3 test_clipped.py. On the same 3344 exact model
cases as test_waves.py, depth two with all heights reached optimum 3307
times, improved over schedule at precision eight 298 times and was never
worse on this set. The largest observed ratio to optimum was 25/24.
The geometric variant at depth two and precision two was separately
checked against its bound. No wall-clock or hardware advantage is inferred.
