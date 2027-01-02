# Strict bandwidth windows under plan switching

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
Partial result for [CS-A-ARCH-0049](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0049),
motivated by [Zhang's AMX study](https://arxiv.org/abs/2612.49098).

Take a positive bandwidth ratio x=B_L2/R_M. In units of time multiplied
by R_M, assume a fixed feasible plan has bottleneck cost max(c,b/x),
where c incorporates compute, throttling and other bottlenecks independent
of x, and b is L2 traffic. This requires perfect bottleneck overlap and
fixed plan parameters. The example uses abstract positive coefficients,
not measured AMX schedules.

Against a separate plan (d,a), a fused plan (c,b) wins strictly iff
(c<d or cx<a) and (b<dx or b<a). Cross.lean proves this equivalence.
Intersect over separate plans: retain the largest b/d when b≥a and
the smallest a/c when c≥d, defaulting to zero and infinity. The union
over fused plans gives all winning ratios. Merge overlapping open intervals
but preserve a tie at touching endpoints. For F fused and U separate plans
this costs O(FU + F log F) rational comparisons and arithmetic operations.

The two fused plans (5,1),(2,5) and two separate plans (3,3),(1,7)
give exactly (0,3/5) union (5/3,7/2), as verified in Cross.intervals.
There need not be a single crossover for arbitrary finite menus.
Run python3 cross.py to compare against direct lower envelopes at all
breakpoints and between them for 6,561 pairs of two-plan menus with
coefficients in {1,2,3}. Realizability by specific cache and pipeline
schedules, power coupling and safe adaptive policies remain separate.

## Three-mode overlap and tile enumeration

Power.lean assumes exact normalized work m,v and positive time prices
a,b,c for one unit of matrix-only, vector-only and paired work.
These prices may be reciprocal frequency factors at the three active
corners after enforcing a power limit. No arbitrary interior utilization
is assumed. With free interleaving of independent panels and no startup,
the paired volume z ranges from zero to min(m,v). The optimum is maximal
overlap for c ≤ a+b and zero otherwise. Taking the max with a fixed
memory floor preserves optimality. For any prices u ≤ a, w ≤ b, u+w ≤ c,
the cost is at least m*u+v*w. The proof constructs attaining dual prices.
Signed prices are allowed because the work constraints are equalities.

tiles.py enumerates uniform divisor tiles with a two-level panel model.
The L1 panel uses reduction width r, L2 uses k, and each has one INT32
output tile. Separate reduction reserves a second staging tile and charges
an extra INT32 write and read per reduction at both interfaces. The model
streams each panel once per output block, processes moduli sequentially,
and assumes reduced partials stay resident. Absolute carry plus r times
the squared operand bound must fit positive INT32. This sufficient guard
does not exploit cancellation. Prices are specified independently of x.
The objective assumes complete overlap with both traffic streams.
Different feasible k may tie. best selects the lexicographically first
minimum. The model excludes packing, reconstruction, prologues and tails.
It does not assert an optimum over arbitrary concave clock surfaces.

Run python3 tiles.py for 11,664 exhaustive overlap checks including the
dual bound, 60 comparisons with direct tile optimization, and 12 deliberately
infeasible overflow cases. These are mathematical tests on synthetic inputs.

## Continuous utilization

Fluid.lean considers a fluid pipeline with exact divisible normalized
work m,v. A schedule of C positive cycles has mean utilization (m/C,v/C).
Weights in Mix are fractions of cycles, not fractions of elapsed time.
Frequency is positive and concave on a convex feasible set. Its reciprocal
is convex, so averaging utilization preserves work and cannot increase
elapsed time. Fluid.deadline proves equivalence at every deadline, including
a fixed bandwidth floor. This is a different feasible set from the discrete
three-mode model. No startup, switching costs or ordering constraints enter.

For a linear power cap and clock min_i(a_i−b_i x−c_i y), put t=1/C.
Maximize the minimum of t(a_i−t(b_i m+c_i v)) on the feasible ray.
All active-piece changes are line intersections. Check these, the right
endpoint and each concave piece's stationary point. Zero cannot win for
positive work and clock. fluid.py uses exact rational arithmetic. For
nonnegative slopes b_i,c_i a global certificate uses an active quadratic
with nonnegative derivative for the left half and one with nonpositive
derivative for the right, unless already at the upper endpoint. Fluid.peak
checks this two-piece bound. Every additional piece only lowers the minimum.

Run python3 fluid.py for 1,536 independently checked tangent certificates.
The menu adapter searches fused simultaneous utilization and serialized
separate phases, then imposes the L1 traffic floor. The resulting rows
feed the L2 window comparison. Sample numbers are synthetic normalized
costs, not processor measurements.

## Strict componentwise safety and adaptive refinement

For an output y with a certified absolute error radius r≥0, require
2^52 |y−x| < |x| for nonzero exact x, and exact zero for x=0.
Guard.sharp proves that safety for the whole closed rational interval
is equivalent to (y,r)=(0,0) or (2^52+1)r < |y|. The near-zero endpoint
is decisive. This is a robust test given the interval, not a method of
deriving implementation error bounds. All component tests must pass.

Without input restrictions there may be no feasible policy. The scalar
dot product of 2^(-537) and 2^(-538) is 2^(-1075). Both inputs are
normal binary64 numbers. Every finite [binary64 output](https://docs.oracle.com/cd/E19957-01/806-3568/ncg_math.html)
is a multiple of 2^(-1074), so in units of the exact answer the output
is an even integer. Guard.halfQuantum proves impossibility in these units.
A binary64 fallback cannot repair this. The counterexample assumes error
relative to the exact mathematical product, not a rounded reference.

For feasible inputs guard.py computes the minimum expected additional
time over a finite observation DAG with known conditional probabilities.
The state must contain all available decision information. Actions are
return, certified fallback if available, or an incremental modulus choice.
Every positive-probability child must be feasible. The input must include
all possible outcomes with positive mass for a hard guarantee. Unknown
fallback costs or uncertified alternatives should be omitted. None means
no admissible policy. Bell.optimal verifies the lower-bound certificate:
any subsolution of the one-step inequalities bounds every feasible
policy value from below by rank induction. The minimizing action attains
equality. Use zero continuation mass at terminals and normalized mass
otherwise. The proof also applies to nonnegative weights more generally.

Run python3 guard.py for 110 threshold cases, 3,125 small policy comparisons
and the underflow example. This does not supply empirical transition laws
or certify the error of an actual AMX kernel.

## Combined formalization

Full.lean adds the divisor-tile feasibility predicate, explicit traffic
and time functions, and a joint optimum over tiles and overlap amounts.
Panel.window compares reoptimized fused and separate envelopes. Bell.attain
constructs the value function by induction over remaining observation rank.
All model-specific assumptions above still apply. In particular, observation
laws and conservative error intervals are inputs to the policy.
