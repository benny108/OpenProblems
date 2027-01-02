# Quantile calibration by conflicts between response curves

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
[CS-A-SYS-0047](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-SYS-0047)
is motivated by [Yun et al.](https://arxiv.org/abs/2612.49644). Count distinct
configurations revealing exact success rates as in the displayed minimax
objective. A single Bernoulli observation does not reveal such a rate.

## Exact characterization

Use all admissible responses, including the permitted proxy discrepancy.
Fix K, held-out U and q=ceil((1-delta)|U|). Within every group of responses
with identical observations, retain at least q coordinates for each response.
A coordinate cannot be retained by two responses that differ there by more
than twice the target radius. This condition is necessary by the triangle
inequality. It is sufficient even for infinite families. At each coordinate
predict the supremum of retained lower endpoints, or zero if none. All
retained upper endpoints bound that supremum. Clip to [0,1] if desired.
Cover.lean proves both directions over a conditionally complete ordered field.

Thus the optimal radius for K is half the smallest possible worst retained
pair separation, counting an empty maximum as zero. For an arbitrary
response family, take the product of one finite discrete choice of q-subsets
per response. Every pair constraint is closed. Compactness gives attainment
at the infimum by intersecting nested feasible sets. Equivalently, a failed
radius has a finite witness by the finite intersection property. Minimize
over the finitely many K and scan k in increasing order for the first
feasible radius. There may be none below N. This does not require monotonicity
in k, since changing K also changes the denominator of the quantile.

design.py handles finite rational families. It branches on which endpoint
of a conflict to remove at the disputed coordinate. A response may spend
at most |U|-q removals. The midpoint of the remaining extreme values is
an alternative estimator. Binary search uses only zero and half pair gaps
for a fixed K. Arbitrary family generation is external. Run python3
check_design.py for 240 small comparisons against exhaustive midpoint
tables and an infeasible example. The exact search can take exponential time.

## Failure of raw-feature design rules

For m≥2 let N=4m. Take one layer of unit weight and sensitivity, widths
x=2,...,N+1, memory x and distortion D-x with D=N+2. Every width is the
unique optimum at its own budget. Use the three monotone success curves
1{i≥jm} with zero-based index i=x-2 and j=1,2,3. These are also unit
Lipschitz on the discrete memory axis. Take eta=0, epsilon=1/4 and delta=1/10.
The family is parametric, with the threshold as its parameter.

One observation leaves two curves indistinguishable. Their disagreement
includes a whole m-point block outside K. Two error allowances total at
most 2 floor((N-k)/10)<m. Hence one curve fails, even with arbitrary
predictions. One observation in each middle block distinguishes all three,
so the exact minimum is two.

For 2≤k≤m every determinant maximizer on raw rows (D-x,x) avoids both
middle blocks. Otherwise an interior selected x has unused candidates
on both sides in the outer blocks. Fixing the other rows, the determinant
is a strictly convex quadratic in x with leading coefficient (k-1)D².
Replacing x by one of those candidates strictly improves it. At k=1
even favorable tie breaking fails. Full-matrix leverage also takes only
outer points through k=m because the column space is that of (1,x) and
leverage is 1/N plus squared distance to the mean divided by total
centered sum of squares. Neither method has a uniform constant factor.
This concerns unregularized raw-feature determinant maximization and
top-k leverage, not feature maps tailored to the response family.

Exchange.lean proves the determinant exchange and two-response obstruction.
Run python3 check_exchange.py to check all maximizers through k=m on
four frontiers. Full.lean also proves compactness-based attainment, minimax selection and the least feasible query count. The family embedding and asymptotic comparison remain external.
