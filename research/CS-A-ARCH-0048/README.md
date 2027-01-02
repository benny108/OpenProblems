# Prefix allocation for tapered binary grids

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
Partial work on [CS-A-ARCH-0048](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0048),
motivated by [GoldenFloat](https://arxiv.org/abs/2606.05017v5).

Fix consecutive positive binades with normalized coordinates in [1,2].
A bin with f fraction bits stores 1+j/2^f for 0 ≤ j < 2^f. The next
bin supplies its upper endpoint. Reserve one payload for the final endpoint.
For b nonsign bits the exact capacity constraint is sum 2^f ≤ 2^b−1.
Necessity counts labels. For sufficiency place the largest blocks first.
Every previous length is a multiple of the current one, so each aligned
block has a common prefix and all possible trailing fraction bits.
The next unused word supplies the endpoint. This is a custom codebook.
It does not assume undocumented special values or biases of a named codec.

Gap.lean proves the sharp nearest-endpoint relative error test on any
positive interval over a linearly ordered field. The midpoint attains
(b−a)/(b+a) for adjacent levels a,b. Within a bin the first gap therefore
controls the maximum at 1/(2·2^f+1). For m bins the greatest achievable
minimum f is floor(log2((2^b−1)/m)) when m fits. Uniform precision attains
it. On m=2^e−1 bins the static split with b−e fractional bits attains the
same worst error, with the last exponent pattern reserved. Tapering can
still exploit surplus labels to lower weighted risk.

Run python3 taper.py. The dynamic program stores nondominated pairs of
maximum error and total mass-weighted absolute relative error at each
exact label cost. Adding a bin takes a maximum and a sum, both monotone,
so deleting dominated prefixes loses no frontier values. Samples use
exact rationals and global masses, normalized within-bin coordinates,
and no clipping. Divide weighted risk by total positive mass for a mean.
The independent enumeration covers 30 small configurations with dyadically
decaying mass by exponent. There is no continuous tail or circuit result
here. The state count can be exponential in width.

## Continuous Pareto inputs including saturation

Let X have survival S(x)=x^(-p) on x≥1, p>0. For adjacent levels a,b
and midpoint m, split the nearest-neighbor integral at m. Write
U(x)=E[1{X≥x}/X]. Integrating p x^(-p-2) gives U(x)=p S(x)/((p+1)x).
The contribution to mean absolute relative error is

    S(a)-S(m)-a(U(a)-U(m)) + b(U(m)-U(b))-S(m)+S(b)
    = (S(a)+S(b)-2S(m))/(p+1).

The saturated ray above the largest level L contributes S(L)/(p+1).
Over the entire unbounded support the supremum error is always one.
Accordingly report the in-range maximum and the unconditional mean separately.
Risk.lean checks the algebra from the moment identities and the exchange
inequality. The density integral and algorithm argument are on paper.

Scaling a bin by 2^i multiplies the risk by 2^(-ip). Refinement nests the
old grid and strictly improves a neighborhood of each new level. Therefore
exchanging an earlier coarse and later fine bin strictly lowers the mean
without changing label count or maximum error. All undominated allocations
are nonincreasing. For each prefix cost and last width keep only the smallest
risk, since the last width fixes both the minimum precision so far and the
set of allowed suffixes. This yields tail.py for positive integer p using
exact fractions. The derivation applies also to real p>0.

Run python3 tail.py. Independent integration by Voronoi regions and exhaustive
allocation agree on 60 parameter triples, covering 2,607 feasible allocations.
For five payload bits, seven bins [1,128] and p=1, the frontier is

| Fraction widths in increasing exponent order | In-range maximum | Unconditional mean |
|---|---:|---:|
| 2 2 2 2 2 2 2 | 1/9 | 0.04997485 |
| 3 3 2 2 1 1 1 | 1/5 | 0.03509560 |
| 3 3 2 2 2 1 0 | 1/3 | 0.03431444 |

These values describe the mathematical input law and the specified prefix
family. The computation enumerates grid gaps and is intended for small widths.

## Decoder boundary cost

Consider a combinational DAG of unit-area, unit-delay Boolean gates with at
most two inputs, free constants, wires and fanout. The interface forwards
the raw payload and reports the regime mask. For a fixed field boundary
this mask is constant. For unary leading ones with the all-ones word
allowed, mask bit i is the AND of bits 1 through i, for 1 ≤ i ≤ r.
Here r=N−1 excludes the sign. No lane index or auxiliary metadata is
provided. This measures boundary extraction only.

The last output depends on all r bits, witnessed by flipping each bit
of the all-ones word. Trace the cone backward in reverse topological order.
Replacing a live gate by its inputs adds at most one live wire. In one
backward layer expand only original live gates of greatest remaining
depth, at most the size of the frontier. The new frontier at most doubles.
Cone.lean verifies these two counting arguments on finite sets. The
translation from a circuit and the sensitivity argument are on paper.
The resulting minima are r−1 gates and ceil(log2 r) layers separately.
A serial AND chain attains the first. Parallel prefix doubling attains
the second with k r − 2^k + 1 gates for k=ceil(log2 r).

For r≥4 no single circuit attains both minima. At r−1 gates all gates
must belong to the last output cone. The cone has at least 2r−1 vertices
including the r inputs and at most 2r−2 edges. Connectivity forces a tree.
Each nontrivial prefix must be a different gate, and its subtree contains
the first i leaves by sensitivity. These subtrees share leaf 1 and hence
are nested. Their r−1 gates force a path of length r−1. Thus the depth
minimum requires extra area. In this interface static extraction strictly
beats unary extraction in both costs for every r≥2. No conclusion about
an entire floating-point codec, arithmetic datapath or silicon timing follows.

Run python3 regime.py. The checker proves by interval composition that each
output covers exactly its required input prefix and measures its logic depth.
It checked both constructions at all 1,021 widths from 4 to 1024. At N=16
the (gate count, depth) pairs are (14,14) and (45,4). At N=1024 they are
(1022,1022) and (9207,10).

## Exact conversion of representable values

A separate comparison uses a shared canonical interface, sign, two binary
exponent bits and N−2 aligned fraction bits. Take normal magnitudes only,
with exponents starting at zero. No NaNs, zero, rounding or exceptional
values. Static payloads with one or two exponent bits convert by padding
and projection. Both directions have zero Boolean cost with free wiring.
For a tapered code use the prefix 0 for exponent zero with N−2 fraction
bits and prefixes 10 and 11 for exponents one and two with N−3 bits.
Put the common N−3 high fraction bits on fixed wires following the first
two payload bits x,y. In the short-prefix case y is the least significant
fraction bit. This bit order is part of the format.

The three remaining canonical bits are x AND y, x AND NOT y, and
NOT x AND y. Inverse conversion on valid inputs takes the OR of the
first two for x and of the first and third for y. Fixing the other wires
to zero gives four rows. Each distinct required truth column absent from
the input costs at least one single-output gate, even with fanout and
arbitrary two-input Boolean functions. Codec.lean proves matching lower
and upper bounds on these four rows. The same gates work for every value
of the forwarded bits, so the exact sizes are three and two respectively
and each depth is one, for all N≥4. No assumption about a particular
manufacturing process enters this comparison.

More generally, consider a complete binary regime prefix tree with all
payloads valid, distinct exponents per leaf and all leftover bits used
for a normalized fraction. If leaf lengths vary, the last canonical
fraction bit at maximum precision is one on strictly between zero and
half the payloads. Indeed it is balanced only within the shortest leaves
and zero elsewhere. It cannot be a wire or constant. Conversely a
wire-only exact encoder must use that bit to distinguish two shortest-leaf
values differing only there. A bijection onto all payloads would then
make that bit balanced, a contradiction. Thus both directions need
positive area and depth, and static slicing strictly wins in this model.
This concerns lossless conversion on valid representations, not rounding
arbitrary real inputs or a claim about all named tapered formats.

## A general obstruction and a second construction

Balance.lean abstracts the complete valid code space into paired values
A × Bool and remaining values B. For a variable-length complete prefix
tree, take A to index maximum-precision values with the final fraction bit
removed, and B to contain all shorter-precision values. Both groups are
nonempty. Zero padding fixes that canonical bit at false on B. A raw wire
can be flipped by a permutation of the payloads. No such permutation
flips this canonical bit, because the true values cannot cover both the
paired false values and B. Exact encoding must distinguish each pair.
The proof excludes both directions of wire-only conversion for **any**
bijection to the full raw bit cube. Reserved words or side metadata can
invalidate this argument.

Codec.reordered tests the alternative assignment 00→0, 01→1, 1→2.
For leading raw bits x,y, canonical exponent high is x, low is (!x AND y),
and the extra fraction bit is (x AND y). Inverting takes one OR. Exact
costs are two decoder gates and one encoder gate at depth one each.
Compared to the earlier three/two construction this moves the extra
precision from exponent zero to exponent two. The represented set changes.
Under a decreasing Pareto weight that move increases the mean error on
the three binades under the shared-endpoint convention. The lossless
codec itself does not reserve a fourth exponent's endpoint.

## Matching the full code space to the error calculation

fullcube.py uses every nonsign payload, including the last word. Thus
sum 2^f equals 2^bits. There is no extra level at Z=2^n. Let A be the
last stored level and M=(A+Z)/2. Remove the virtual final gap from the
sum of complete-bin risks and saturate from A instead. The net correction
is (2S(M)−S(Z))/(p+1). The first gap of the last bin only exists when
its width is positive. The peak is taken on [1,A].

For fixed last width, sort just the preceding bins in decreasing width
by the exchange argument. The last bin controls both A and the correction
and must not be sorted away. For each cost and minimum prefix width retain
the least risk. The residual budget must be a power of two, which uniquely
determines the last width. Filter the resulting triples by larger A,
smaller in-range peak and smaller unconditional mean. Cube.lean verifies
the correction algebra and the exact comparison threshold for exchanging
the first and last widths. The algorithm itself is checked independently
by direct integration on 681 allocations across 75 parameter triples.

For N=5 including sign, the two Codec.lean constructions give the following
values for Pareto exponent p=1. Gate counts refer to exact conversion,
while risks refer to nearest rounding onto that same set of values.

| Widths | Decoder gates | Encoder gates | Maximum level | In-range peak | Mean |
|---|---:|---:|---:|---:|---:|
| 3,2,2 | 3 | 2 | 7 | 1/9 | 0.09993546 |
| 2,2,3 | 2 | 1 | 7.5 | 1/9 | 0.10427836 |

The less expensive codec extends the range and increases the mean error.
Both constructions have one gate layer in each direction. Neither result
predicts gate count for a circuit that also rounds arbitrary inputs.

## Verified allocation search

Frontier.lean implements a second algorithm. For each bin its choices
contribute label count, additive range contribution (only the last bin
contributes), maximum gap error and additive risk. The final bin omits
the last gap and adds the saturated ray. Equal-cost pruning keeps a
subset covering every discarded row in all three objectives. Joining
any fixed option preserves coverage. Induction gives the same feasibility
answer as full enumeration for every exact budget and simultaneous triple
of rational thresholds. This preserves attainable frontier values, not
every encoding tied at those values. Use positive integer tail exponent,
positive bin count and payload bits. A static split occurs as the uniform
allocation with 2^e bins of width bits−e. Compare different bin counts
by union followed by dominance filtering.

Run python3 compare.py with Lean 4.36 and Mathlib on the import path.
All 75 small frontiers matched fullcube.py exactly as sets of rational
triples. The Lean code does not use the exchange-based pruning of the
Python implementation. The probability integral interpretation remains
a separate mathematical derivation.

## Combined target and finite synthesis

Full.lean combines the gap bound, threshold search, static inclusion,
Boolean synthesis, support bounds and conversion results. For static
exponent count e and fraction width f the uniform list is an actual
candidate with exactly 2^(e+f) labels. Synth.lean independently gives
the exact finite area-depth recurrence. Each wire stores its truth
column on valid inputs and its depth. Start with input and constant
columns at depth zero. One step either retains the state or adjoins
a column from two available wires and a binary Boolean function.
The recurrence is complete by removing the final gate of a topological
ordering. Sharing is allowed. A target is feasible precisely when all
output columns occur within the deadline in a single reachable state.
This exponential search gives a mathematical test and does not imply
practical synthesis at large widths.
