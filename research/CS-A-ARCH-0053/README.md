# Split-KV scheduling by height and fan-in
Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

## Offline complexity

[Strong hardness reduction](Strong.md) gives a written proof of strong
NP-completeness for synchronous sorted waves with maximum reduction.
It includes a [constructive compiler](strong.py), [unit checks](test_strong.py)
and [Lean equivalence between exact cover and deadline feasibility under the construction hypotheses](StrongCore.lean).
The separate binary gap reduction below addresses approximation.
Neither reduction has yet been compiled into the formal stack machine.

## Online classification in the proposed formal model

[Online.lean](Online.lean) is a standalone proof of
`Boundless.Curated.CS_A_ARCH_0053.onlineAnswer : ZeroRatio ∧ ProbeCount`.
It includes the exact proposed statement from [PR 3362 at 3d74041](https://github.com/BoundlessResearch/OpenProblems/pull/3362/commits/3d74041b285b58871fea9445cb3df8b8ae8f0080).
Run with Lean 4.36.0 in the repository's Mathlib environment. The
theorem uses only propext, Classical.choice and Quot.sound. Compile
this file independently of FiniteTest.lean, which shares declarations.

For known positive reduction intercept and unknown positive real
launch, streaming and slope costs, the policy sees exact scalar times
only for legal plans of the target batch. The proof establishes:

* `zeroSharp` gives the exact zero-probe threshold for every batch.
  Any finite guarantee requires no splitting. The tile-volume bound
  is attained in its streaming coefficient by splitting into unit tiles.
* `sameBatchThree` chooses a basis of actual plan rows in three
  dimensions. Equal readings on those rows imply equal costs everywhere.
  A minimizing output can be selected for every consistent transcript.
* `sameBatchLower` proves that two adaptive probes fail on the batch
  (19,4) at width three for relative error at most 1/240. The proof
  checks all 76 plans using the actual layer cost, scales the example
  to arbitrary known positive intercept, and uses real null directions.
* `finiteTest` handles arbitrary error by bounding finite witnesses of
  insufficient depth. It is an information criterion, not a fast solver.

These results establish the online conjuncts only. The complexity
conjuncts StrongHard or PseudoPoly, and Gap, are outside this Lean theorem.

Partial result for [CS-A-ARCH-0053](https://boundlessresearch.github.io/OpenProblems/brief/CS-A-ARCH-0053.txt).
We study synchronous waves sorted by decreasing duration and the maximum reduction barrier. No GPU measurements. The first two algorithms below do not address dynamic list scheduling. See the later sections for hardness and probe results.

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

# A 9/8 approximation barrier for synchronous Split-KV waves

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial result for [CS-A-ARCH-0053](https://boundlessresearch.github.io/OpenProblems/data/p/CS-A-ARCH-0053.json),
parts 1 and 2. The GPU motivation is [Lai and Hsu, WaveFit](https://arxiv.org/abs/2612.48034).
The theorem concerns the mathematical model in the question, without
hardware measurements. Use binary integer lengths and capacity, positive
rational coefficients, synchronous waves of at most W blocks, and a single
maximum reduction charge (zero for no splits). The scheduler can sort
blocks in descending duration. Sequence labels can always be permuted to
sort lengths.

**Claim.** Unless P = NP, for any fixed ratio 1 ≤ ρ < 9/8 there is no
deterministic polynomial-time ρ-approximation. This excludes a PTAS and
an FPTAS for variable binary W. This binary gap reduction alone does not establish strong
NP-hardness, address dynamic LPT or other reduction scheduling, or settle
the profiling question by itself.

## Wave cost as a capacity certificate

Set α = 1 and β = 2. For splits k let N(t) be the sum of k_i over
sequences satisfying t k_i < L_i. These are precisely the blocks of
height above the nonnegative integer t. At least ceil(N(t)/W) waves
meet this threshold. Sorting attains all these minima simultaneously
because each such set of blocks is a prefix. Summing layers, minimum
attention cost equals

    c(0) + 2 Σ_{t≥0} c(t),   c(t) = ceil(N(t)/W).

The first term counts launches and the sum counts wave maximum heights.
All terms beyond total tile count vanish. In Lean, Budget8 asks for
upper bounds c(t) meeting the capacities and cost at most eight, with
four extra layers included. This is equivalent by monotonicity and the
simultaneous attainment above.

## Reduction

Use [Karp's PARTITION problem](https://doi.org/10.1007/978-1-4684-2001-2_9)
on positive integers a_i summing to 2A. Odd totals are immediate no
instances and can be mapped to the even-total no instance (1,3).
Set W = 6A+2. Create lengths 6a_i and two extra lengths 2 and 6A+4.
All are even and their total is exactly 3W.

At cost at most eight, three waves are impossible since each costs at
least three. One wave would require all heights at most three. Then
3W = Σ L_i ≤ 3 Σ k_i ≤ 3W, forcing every length to be divisible by
three, contrary to the length two. Two waves can have maxima at most
two and one respectively. Let D index sequences above height one.
Then

    3W = Σ L_i ≤ Σ k_i + Σ_{i∈D} k_i ≤ 2W + W.

Equality forces the height-one sequences to have total length W.
Conversely, given such a subset, split its sequences into unit tiles
and the rest into two-tile blocks. Both waves fill exactly and cost
five plus three. A subset of length W must exclude 6A+4 and include
2 by reduction modulo six. Thus the original selected integers sum to
A. This proves the equivalence in both directions.

For example a = (1,1) gives W = 8 and lengths (10,6,6,2). Splits
(5,3,6,2) produce eight height-two blocks and eight height-one blocks.
For a = (1,3) the lengths are (16,6,18,2) and no subset totals W = 14.

## Positive reduction charge and bit complexity

Choose a fixed positive integer D₀ large enough that ρ(8+1/D₀) < 9.
Take γ₀ = γ₁ = 1/(D₀(3W+1)). Since every split count is at most 3W,
the maximum reduction is at most 1/D₀. A yes instance has total cost
at most 8+1/D₀. A no instance has integer attention cost at least nine,
so its total is at least nine. Comparing an approximate solution to
nine decides PARTITION. All numbers have polynomial bit length. Given
splits, sort the sequence heights, grouping equal heights. For each
distinct height h with preceding and ending cumulative block counts
u and v, add (1+2h)(ceil(v/W)−ceil(u/W)). This evaluates the schedule
in polynomial bit time without expanding blocks or layers.

**Verification scope.** Proof.lean proves SplitWave.partitionIff,
including the full capacity-certificate equivalence to the input
partition on the constructed instances. The scheduling interpretation,
bit complexity, reduction-charge estimate and approximation consequence
are proved in prose. This is an auxiliary theorem for an unstated problem.

## Three exact scalar probes are necessary and sufficient at small error

For part 2, fix the synchronous sorted-wave model, maximum reduction,
known capacity and known positive γ₀. The three unknown coefficients
α, β, γ₁ are arbitrary positive rationals. A probe chooses a legal
batch and split vector and returns **one exact total time** at the
same hardware parameters. Choices may be adaptive. The policy is
deterministic and computation between probes is unrestricted.
This specifies an oracle where the question leaves the interface open.

For 0 ≤ ε ≤ 1/240, the worst-case minimum number of probes for a
(1+ε)-optimal plan is **three**. The lower bound uses a single target
batch and holds even with off-batch probes. Larger tolerances, noise,
randomized guarantees and an unknown γ₀ are outside this claim.

### Reconstruction

Time a single sequence of length one unsplit, length two unsplit, then
length two split into two blocks. Denote the times by t₁,t₂,t₃. With
w = ceil(2/W), the answers are α+β, α+2β and w(α+β)+γ₀+2γ₁.
Recover α = 2t₁−t₂, β = t₂−t₁, γ₁ = (t₃−wt₁−γ₀)/2. Evaluate
the finite plan set and take a minimum. This bounds information cost,
not computational time. If probes must use the target batch, subtract
the known fixed charge for each split plan and probe any basis of the
span of the plan feature rows (wave count, sum of maximum heights,
charged maximum fan-in). At most three rows determine every plan cost
by linear combination, even at deficient rank.

### Two adaptive probes cannot suffice

Use lengths (19,4), W = 3 and γ₀ = 16. At the center (α,β,γ₁) =
(1,2,1), the minimum is 39. The table gives four tied plans. The last
column is zero for no split. The fixed charge is applied once whenever
that column is positive.

| Splits | Waves | Sum of heights | Charged fan-in |
|---|---:|---:|---:|
| (1,1) | 1 | 19 | 0 |
| (2,1) | 1 | 10 | 2 |
| (5,1) | 2 | 8 | 5 |
| (3,3) | 2 | 9 | 3 |

For two sequence types the taller blocks occupy the first ceil(count/W)
wave maxima. Remaining maxima have the shorter height. Lean verifies
the minimum over all 76 plans by this formula. Rescaling all coefficients
by γ₀/16 transfers the example to any specified positive rational γ₀.

Follow the two probes on the center transcript. Each time is affine in
the displacement from the center. The two rows share a rational null
direction d = (x,y,z), normalized to maximum absolute coordinate 1/2.
Both center ± d are positive and give identical answers, including to
the adaptively chosen second probe. Hence the output plan is the same.
Its two costs sum to at least 78, twice its center cost lower bound.

If the plan were within 241/240 of optimum at both points, compare
it at the plus point against any tied row and at the minus point
against any other tied row. Adding shows that the absolute difference
between their directional slopes is at most 78/241. Relative to the
first row, the three differences are

    a = −9y + 2z,   b = x − 11y + 5z,   c = x − 10y + 3z.

Write R = 78/241. Since y = (b−c−a)/8, we have |y| ≤ R/4.
From 2z = b−c+y we get |z| ≤ 5R/8. Also
16x = 17(c−a) + 6(c−b) − b,
giving |x| ≤ 24R/16 < 1/2. This contradicts normalization.
Policies stopping earlier can pad with unused probes.

SplitProbe.twoInsufficient checks the adaptive lower bound for even
arbitrary rational affine queries with positive first coefficient.
SplitProbe.threeSuffice verifies the reconstruction identities. The
model interpretation, scaling and same-batch basis argument are in prose.

The exact reconstruction is implemented in probes.py.

## Finite certificates of insufficient probe depth

FiniteTest.lean contains the proposed model from PR #3362 at 3d74041
followed by proofs of finiteFailure and finiteTest. Here the oracle is
restricted to the target batch, and the unknown parameters range over
positive reals. For P legal plans, failure of every depth-n strategy
on a hardware set has a witness of at most P^(n+1) settings in that set.
At depth zero take one counterexample per output. At positive depth,
for each possible first plan choose a response for which no depth-(n−1)
continuation works. Such a response exists, since otherwise a continuation
could be chosen for each response. Take the union of the recursively
obtained witnesses. Any proposed first query has a failing branch in
this union. The converse follows by restriction.

The bound concerns cardinality, not a fixed test grid. For each finite
set, enumerate first plans, group settings by equality of the timing
returned, and solve the residual tests on those groups. At depth zero
seek one plan meeting every inequality. For rational known intercept
and tolerance, feasibility of a failing set of bounded cardinality can
therefore be expressed by a finite Boolean combination of rational
linear inequalities in its unknown hardware coordinates. This gives
a decision procedure in principle, without a practical runtime claim.
