# Paired text interventions with representation and annotation error

Bin Huang (@benny108), with OpenAI Codex assistance in derivation, coding and verification. AI-assisted paper proof pending independent review. [Boundless Research C11](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0089.json) · [Proposed statement at adb325b](https://github.com/benny108/OpenProblems/blob/adb325b2d73cd0cc6bff6a6b7eaba69dc7d1cd30/formalizations/CS-H-CI-0089/Statement.lean) · [Licence](https://github.com/BoundlessResearch/OpenProblems/blob/main/LICENSE). The paired design is a specific formulation of the catalogue question.

## Claim

For the exact experiment in [PR 1441](https://github.com/BoundlessResearch/OpenProblems/pull/1441), both inequalities in OpenProblem hold with c=1/108 and C=48. Write B=G+H+A, q=1−m/n and R(b)=(b/n)² q/(1+mb/n). The joint risk has order R(B). Annotation-only risk has order ((G+H)/n)²+R(A). All claims use squared error of the population mean contrast. The population is fixed when averaging over the estimator seed.

## Upper bounds

Take the mean machine-label contrast as baseline. For joint checking let D be the per-context gold contrast minus the label contrast. For annotation checking replace gold by rendered. Put b=B and b=A respectively. The triangle inequality, the unit Lipschitz condition and the two arm budgets imply Σ|D|≤2b. Since each contrast lies in [−1,1], ΣD²≤4b. These bounds allow complete dependence among errors.

Set t=mb/n. If t≤1/2 use the baseline. Its squared error against the chosen contrast mean is at most 4(b/n)². For positive integer b we have q≥1/2, hence this is at most 12R(b). For b=0 the residual vanishes. Otherwise take the baseline plus the mean D from a uniform size-m sample without replacement. Encode the sample by a uniform seed over permutations and query the first m indices. This fits Plan, with finitely many seeds and rational outputs. Pairwise inclusion probabilities m(m−1)/(n(n−1)) give unbiasedness and variance

    q Σ(D−mean D)² / [m(n−1)] ≤ 4b q / [m(n−1)] ≤ 24R(b).

The last inequality uses n/(n−1)≤2 and (1+t)/t≤3, and also holds at a census. For annotation checking the rendered and gold means differ by at most 2(G+H)/n. Applying (x+y)²≤2x²+2y² gives the claimed common upper constant.

## A hidden-bit lower bound

For an integer 1≤b≤n, choose a uniform b-subset of eligible contexts. Draw P uniformly on [0,1]. On eligible positions draw independent Bernoulli(P) bits conditional on P. Other bits are zero. Only the finite binary vector enters the world, so the continuous mixture requires no real-valued parameter in the Lean population. Suppose an audit reveals at most the bit at the queried index and public information. The target is the bit mean.

Give the auditor the eligibility flag as well. Condition on its seed. Cache replies and pad visits to m distinct indices, ignoring extra observations if desired. Conditional on the observed flags and bits, unvisited flags are exchangeable and uniform with the remaining count. Equivalently one may shuffle the flags in visit order and use a separate Bernoulli sequence for eligible visits. Thus the number J of eligible visits is independent of that sequence and has mean t=mb/n, even for adaptive choices. The chosen indices add no likelihood once past replies and the seed are known.

Given J=j the number x of observed ones is uniform on 0,…,j by integrating the binomial likelihood. Write a=x+1, d=j−x+1, s=j+2 and r=b−j. The posterior density of P is proportional to P^(a−1)(1−P)^(d−1). For the r remaining eligible bits the conditional squared loss in predicting their sum by z is

    (z−ra/s)² + rad(s+r)/[s²(s+1)].

Conditioning on the next bit yields the recursion in [Audit.lean](Audit.lean). The sum of (x+1)(j−x+1) over x=0,…,j is (j+1)(j+2)(j+3)/6. Dropping the square and averaging therefore bounds the conditional loss below by (b−j)(b+2)/[6(j+2)]. The function (b−j)/(j+2) is convex. Averaging over J and dividing by n² gives

    b(b+2)q / [6 n²(t+2)] ≥ R(b)/12.

Worst-case risk dominates the prior average and a maximizing world exists on this finite support. For zero b the zero world suffices.

## Embedding into the exact public panel

Fix distinct strings for every context-arm pair. Outside these strings extend all maps by zero. All labels are zero. Within each family keep texts and learned maps fixed across every bit vector. Denote the bit of context i by u. Both background maps are constant across the two arms of a context.

| Active budget | Learned and true feature pairs | Learned and true backgrounds | Response at (x,y) |
|---|---|---|---|
| G | (0,0), (0,u) | 0, 0 | x |
| H | (0,1), (0,1) | 0, u | xy |
| A | (0,1), (0,1) | 0, 0 | ux |

On the unit square all three surfaces are bounded and 1-Lipschitz for the sum metric. Gold contrast equals u. At most b ones occur. Each reply in either design is a function of the local bit and fixed information. For joint checking choose the largest budget b. Since b≥B/3, R(b)≥R(B)/9. This gives c=1/108 for the joint design. The A row also gives the annotation-only lower bound R(A)/12.

## Representation floor

Set g=G/n and h=H/n. In all contexts use learned features (0,1−g), learned background g, and response max(0,x+y−1). With zero labels both rendered outcomes are zero. In one world truth equals the learned maps. In the other use true features (0,1) and background g+h. This respects all budgets since g+h≤1. The two gold effects are 0 and g+h. Each seed sees the same transcript under annotation checking. Averaging the two squared losses gives at least (g+h)²/4. Taking the maximum of this floor and R(A)/12 gives at least ((g+h)²+R(A))/24, sufficient for the common constant.

[Floor.lean](Floor.lean) starts with the unchanged PR statement and proves floorBound for its actual adaptive Plan and Estimator types. The local Lean 4.36.0 CLI check passed using propext, Classical.choice and Quot.sound. The remaining minimax arguments above are paper proofs. The cloud check on PR 1441 concerns only the proposed statement. The result does not imply identification in an observational design with unmeasured treatment confounding.
