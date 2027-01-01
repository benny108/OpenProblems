# Predictably scaled streaming contrast

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial construction for [CS-H-CI-0019](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0019.json). Related work includes [anytime DML](https://arxiv.org/abs/2408.09598) and [anytime off-policy inference](https://arxiv.org/abs/2210.10768). No priority claim.

For each history choose q in (0,1), predictions u,v in [0,1] and stake s in (0,1/2] before observing binary treatment A and bounded outcome Y. Let p denote actual assignment probability and b,c the two conditional outcome means. Assume b-c=t is constant across histories and either q=p or both predictions are correct at each step. Identification as a causal effect requires appropriate assignment assumptions.

The score Z(t)=(A-q)(Y-(1-q)u-qv)-q(1-q)t is the augmented inverse-propensity contrast minus t scaled by q(1-q). Its drift equals (p-q)((1-q)(b-u)+q(c-v)). Multiply wealth by 1+sZ or 1-sZ. No positive uniform propensity floor is required. Information can disappear with fast decay and shrinkage is not guaranteed.

Lean 4 Bet349.lean proves StreamDR.anytime for finite branching, arbitrary history state, any finite horizon and either signed stake. Each side crosses 40 with probability at most 1/40. By continuity from below and a union bound, both sides together have infinite-horizon error at most 5%. The last passage to infinite time and grid inversion are mathematical arguments outside Lean.

Use Stream().update(q,u,v,a,y) from stream.py, preferably with Fraction inputs. Positive-stake wealth is nonincreasing in candidate t, negative-stake wealth nondecreasing. A grid crossing rules out the entire corresponding tail. Retaining the boundary grid point rounds outwards, so no grid multiplicity penalty is needed. None denotes an empty set. Exact rationals grow in bit length. Run python3 test_stream.py for deterministic identity checks. No model experiments. The construction does not cover arbitrary heterogeneous marginal effects or merely asymptotically correct nuisance fits.

## Finite-context marginal extension

Compile Marginal350 after Bet349. At each history, before drawing the context, call Marginal.prepare with all possible contexts and their (q,u,v) triples. Call observe with the realized context, treatment and outcome. All q must lie strictly between zero and one. Predictions and assignment may adapt across rounds. The signed base stake has magnitude at most 1/2. For context j multiply it by min_i q_i(1-q_i) / (q_j(1-q_j)). Thus the conditional expected increment given j is a common multiplier times (b_j-c_j-t), assuming the same per-context double robustness condition. Averaging gives zero at the marginal target t even when individual effects differ. The context law may change if this marginal mean remains constant at every history.

StreamDR.marginalAnytime proves the one-sided finite-horizon crossing bound for this equalization condition. Use the same two-tail argument as above. The exact checks in test_marginal.py enumerate both treatments in two equally likely contexts with opposing effects. At q=(1/2,1/10) the original constant-stake factor would average 51/50 on the positive side at zero, whereas the corrected factor averages one on both sides. This checks the identity, not statistical power. A rare context can make every update small. There is no uniform lower bound on q across time and no general shrinking-width guarantee.

## Continuous endpoints and a sufficient shrinkage condition

Compile Width351 after Marginal350. StreamDR.twoSided bounds the probability that either signed wealth reaches 40 by any finite horizon by 1/20. StreamDR.invert bounds the entire surviving set by a real interval. The following argument connects these results to continuous.py under the same marginal assumptions.

Before the context draw set h to the minimum planned q(1-q) over contexts. Add h² to cumulative H. Let D be the smallest power of two at least max(1,sqrt(H)), and put r=h²/D. The realized stake s=r/[q(1-q)] is at most h/D ≤ 1/4. Define a=s(A-q)(Y-((1-q)u+qv)). For every candidate t in [-1,1], |a-rt| ≤ |a|+r ≤ 2h/D ≤ 1/2. Accumulate A=sum a, R=sum r and V=sum (|a|+r)². Intersect all past intervals [A ± (4+2V)]/R with [-1,1]. An excluded true candidate requires at least one wealth crossing. The calculation uses a constant number of rational accumulators plus the current policy table. Rational bit lengths need not be bounded.

Pathwise, R ≥ H/D and each dyadic scale contributes at most 4 to V because its total h² is at most D². For H ≥ 1, D ≤ 2 sqrt(H), giving raw half-width at most 2(4+8(1+log2 D))/sqrt(H). Thus divergent cumulative squared minimum overlap suffices for vanishing width, including some decaying propensities. A fixed finite grid cannot generally give this resolution. An alternative logarithmic accounting proof is formalized below. No necessity or optimality claim. Run python3 test_continuous.py for deterministic checks.

## Verified shrinkage certificate

Compile Shrink352 after Width351. Run records cumulative H, R and V, starting at zero. StreamDR.fromPolicy verifies a step for any positive h no larger than every planned q(1-q), and a scale D at least one with D² covering the new H and either D=1 or (D/2)² below that H. The least covering dyadic scale has these properties. StreamDR.accounting proves V ≤ 8 log(1+H) and H ≤ 2R sqrt(1+H) by charging each step to a log increment. StreamDR.shrink proves that for every positive epsilon, H ≥ 1 and 1+H ≥ (272/epsilon)^4 suffice for raw half-width at most epsilon. This conservative sufficient condition does not estimate the sample size actually needed. The Python implementation itself is not formally verified.
