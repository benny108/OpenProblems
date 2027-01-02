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
