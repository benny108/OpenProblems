# Predictably scaled streaming contrast

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial construction for [CS-H-CI-0019](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0019.json). Related work includes [anytime DML](https://arxiv.org/abs/2408.09598) and [anytime off-policy inference](https://arxiv.org/abs/2210.10768). No priority claim.

For each history choose q in (0,1), predictions u,v in [0,1] and stake s in (0,1/2] before observing binary treatment A and bounded outcome Y. Let p denote actual assignment probability and b,c the two conditional outcome means. Assume b-c=t is constant across histories and either q=p or both predictions are correct at each step. Identification as a causal effect requires appropriate assignment assumptions.

The score Z(t)=(A-q)(Y-(1-q)u-qv)-q(1-q)t is the augmented inverse-propensity contrast minus t scaled by q(1-q). Its drift equals (p-q)((1-q)(b-u)+q(c-v)). Multiply wealth by 1+sZ or 1-sZ. No positive uniform propensity floor is required. Information can disappear with fast decay and shrinkage is not guaranteed.

Lean 4 Bet349.lean proves StreamDR.anytime for finite branching, arbitrary history state, any finite horizon and either signed stake. Each side crosses 40 with probability at most 1/40. By continuity from below and a union bound, both sides together have infinite-horizon error at most 5%. The last passage to infinite time and grid inversion are mathematical arguments outside Lean.

Use Stream().update(q,u,v,a,y) from stream.py, preferably with Fraction inputs. Positive-stake wealth is nonincreasing in candidate t, negative-stake wealth nondecreasing. A grid crossing rules out the entire corresponding tail. Retaining the boundary grid point rounds outwards, so no grid multiplicity penalty is needed. None denotes an empty set. Exact rationals grow in bit length. Run python3 test_stream.py for deterministic identity checks. No model experiments. The construction does not cover arbitrary heterogeneous marginal effects or merely asymptotically correct nuisance fits.
