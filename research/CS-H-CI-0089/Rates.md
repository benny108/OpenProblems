# Paired text interventions with representation and annotation error

Bin Huang (@benny108), with OpenAI Codex assistance in derivation, coding and verification. AI-assisted paper proof pending independent review. [Boundless Research C11](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0089.json) · [Proposed statement at adb325b](https://github.com/benny108/OpenProblems/blob/adb325b2d73cd0cc6bff6a6b7eaba69dc7d1cd30/formalizations/CS-H-CI-0089/Statement.lean) · [Licence](https://github.com/BoundlessResearch/OpenProblems/blob/main/LICENSE). The paired design is a specific formulation of the catalogue question.

## Claim

For the exact experiment in [PR 1441](https://github.com/BoundlessResearch/OpenProblems/pull/1441), both inequalities in OpenProblem hold with c=1/108 and C=24. Write B=G+H+A, q=1−m/n and R(b)=(b/n)² q/(1+mb/n). The joint risk has order R(B). Annotation-only risk has order ((G+H)/n)²+R(A). All claims use squared error of the population mean contrast. The population is fixed when averaging over the estimator seed.

## Upper bounds

Take the mean machine-label contrast as baseline. For joint checking let D be the per-context gold contrast minus the label contrast. For annotation checking replace gold by rendered. Put b=B and b=A respectively. The triangle inequality, the unit Lipschitz condition and the two arm budgets imply Σ|D|≤2b. Since each contrast lies in [−1,1], ΣD²≤4b. These bounds allow complete dependence among errors.

Write x=ΣD/n and let d be the chosen contrast mean minus the target mean. For joint validation set y=0 and b=B. For annotation checking set y=((G+H)/n)² and b=A. Then d²≤4y by Lipschitz continuity. The baseline error is d−x. If b=0 the baseline suffices. Otherwise t=mb/n satisfies t+q≥1 since b is a positive integer.

When 1+t≤5q use the baseline. We have x²≤4(b/n)²≤20R(b). By (5d+x)²≥0, (d−x)²≤6d²+(6/5)x²≤24(y+R(b)).

Otherwise 2(1+t)≤5t and m>0. Add the mean sampled D to the baseline using a uniform size-m sample without replacement. A uniform finite seed over permutations fixes the first m indices, which can be queried sequentially in Plan. All outputs are rational. With S=ΣD and T=ΣD² the resulting squared risk Z satisfies

    n²(n−1)m (Z−d²) = (n−m)(nT−S²).

To see this, condition on inclusion of the first position, with probability m/n. The remaining sample size is m−1 on inclusion and m otherwise. For offset z, the expected square of z plus the sampled sum, multiplied by n(n−1), equals

    n(n−1)z² + m(n−1)(2zS+T) + m(m−1)(S²−T).

This follows by induction from the two-position case. Taking z=md−mS/n and dividing the expected square by m² gives the displayed risk identity. Thus Z−d²≤4bq/[m(n−1)]≤20R(b), using n/(n−1)≤2 and 2(1+t)≤5t. This gives Z≤24(y+R(b)). At a census the risk is exactly d².

[Sampling.lean](Sampling.lean) verifies the recursive loss identity, correction formula, scaled variance envelope, census equality and scalar inequalities for the two branches. Its recursion uses rational m with zero-weight branches defined algebraically. The sampling interpretation applies to integral m in range. [Residual.lean](Residual.lean) uses the unchanged PR types. It proves the absolute and squared residual budgets for both designs, applies the variance envelope to those residuals, and constructs a census policy. For the actual Estimator risk, censusRisk gives exactly the squared difference between the checked and intended means. In particular jointExact gives zero for joint validation. The CLI check passed with propext, Classical.choice and Quot.sound. [Seed.lean](Seed.lean) connects the recursion to the actual finite-seed Estimator for every positive audit budget up to n. With l positions left and j visits remaining, the seed list repeats the include branch j times and the skip branch l−j times. Each suffix has (l−1)! seeds when its branch is reachable. Thus the complete list has n! entries and implements sampling without replacement. Seed.short verifies the budget, Seed.result evaluates the plan from the public labels and permitted replies, and Seed.actualRisk identifies its risk with Sampling.mse. This is a finite existence construction, not a scalable implementation. The local Lean 4.36.0 CLI check passed using propext, Classical.choice and Quot.sound. [Upper.lean](Upper.lean) combines these steps and proves both complete upper bounds with C=24 for the unchanged PR definitions. UpperBound.both covers n≥2, 0≤m≤n and arbitrary natural error budgets. It selects the baseline when b=0 or n+mb≤5(n−m), and the finite randomized plan otherwise. The theorem does not require the cap on G+H+A used in the lower bound. The local CLI check passed with propext, Classical.choice and Quot.sound.

## A hidden-bit lower bound

For an integer 1≤b≤n, choose a uniform b-subset of eligible contexts. Draw P uniformly on [0,1]. On eligible positions draw independent Bernoulli(P) bits conditional on P. Other bits are zero. Only the finite binary vector enters the world, so the continuous mixture requires no real-valued parameter in the Lean population. Suppose an audit reveals at most the bit at the queried index and public information. The target is the bit mean.

Give the auditor the eligibility flag as well. Condition on its seed. Cache replies and pad visits to m distinct indices, ignoring extra observations if desired. Conditional on the observed flags and bits, unvisited flags are exchangeable and uniform with the remaining count. Equivalently one may shuffle the flags in visit order and use a separate Bernoulli sequence for eligible visits. Thus the number J of eligible visits is independent of that sequence and has mean t=mb/n, even for adaptive choices. The chosen indices add no likelihood once past replies and the seed are known.

Given J=j the number x of observed ones is uniform on 0,…,j by integrating the binomial likelihood. Write a=x+1, d=j−x+1, s=j+2 and r=b−j. The posterior density of P is proportional to P^(a−1)(1−P)^(d−1). For the r remaining eligible bits the conditional squared loss in predicting their sum by z is

    (z−ra/s)² + rad(s+r)/[s²(s+1)].

Conditioning on the next bit yields the recursion in [Audit.lean](Audit.lean). The sum of (x+1)(j−x+1) over x=0,…,j is (j+1)(j+2)(j+3)/6. Dropping the square and averaging therefore bounds the conditional loss below by (b−j)(b+2)/[6(j+2)]. The function (b−j)/(j+2) is convex. Averaging over J and dividing by n² gives

    b(b+2)q / [6 n²(t+2)] ≥ R(b)/12.

Worst-case risk dominates the prior average and a maximizing world exists on this finite support. For zero b the zero world suffices.

## Embedding into the exact public panel

Fix distinct strings for every context-arm pair. Values of the maps on other strings may be fixed by the same decoding convention. The public maps never depend on the bits. All labels are zero. Within each family keep texts and learned maps fixed across every bit vector. Denote the bit of context i by u. Both background maps are constant across the two arms of a context.

| Active budget | Learned and true feature pairs | Learned and true backgrounds | Response at (x,y) |
|---|---|---|---|
| G | (0,0), (0,u) | 0, 0 | x |
| H | (0,1), (0,1) | 0, u | max(0,x+y−1) |
| A | (0,1), (0,1) | 0, 0 | ux |

On the unit square all three surfaces are bounded and 1-Lipschitz for the sum metric. Gold contrast equals u. At most b ones occur. Each reply in either design is a function of the local bit and fixed information. For joint checking choose the largest budget b. Since b≥B/3, R(b)≥R(B)/9. This gives c=1/108 for the joint design. The A row also gives the annotation-only lower bound R(A)/12.

## Representation floor

Set g=G/n and h=H/n. In all contexts use learned features (0,1−g), learned background g, and response max(0,x+y−1). With zero labels both rendered outcomes are zero. In one world truth equals the learned maps. In the other use true features (0,1) and background g+h. This respects all budgets since g+h≤1. The two gold effects are 0 and g+h. Each seed sees the same transcript under annotation checking. Averaging the two squared losses gives at least (g+h)²/4. Taking the maximum of this floor and R(A)/12 gives at least ((g+h)²+R(A))/24, sufficient for the common constant.

[Floor.lean](Floor.lean) starts with the unchanged PR statement and proves floorBound for its actual adaptive Plan and Estimator types. The local Lean 4.36.0 CLI check passed using propext, Classical.choice and Quot.sound. [Reduction.lean](Reduction.lean) checks the three world families, their budgets, the exact estimand and simulation of every adaptive validation plan by a bit reader with the same seed count and budget. Hidden.main proves BitClaim → OpenProblem for the unchanged PR statement, using the two upper bounds and the representation floor. BitClaim asks that for every finite uniform mixture of adaptive readers making at most m queries there exists a binary population with at most b ones and squared risk at least R(b)/12. It remains a hypothesis. The CLI check verifies the implication, not the unconditional lower bound. The cloud check on PR 1441 concerns only the proposed statement. The result does not imply identification in an observational design with unmeasured treatment confounding.

## Adaptive readers and finite weights

[Urn.lean](Urn.lean) reduces the hidden-bit claim to two inequalities. It uses unnormalized weights. With l inert and r eligible positions remaining and predictive counts a,b, the three branches have multipliers l, ra and rb. An eligible observation increments its corresponding count. Complete paths have the usual predictive denominators in common since exactly r eligible positions will be filled. In particular these multipliers are not probabilities for a single step.

Hidden.exchange proves invariance under permutation of the remaining positions. Hidden.pad handles early stopping and repeated queries by consuming a fresh position and ignoring its value. Hidden.adaptive uses the permutation identity at each node, allowing the next position to depend on previous replies. Hidden.fixedWorld sums excess squared losses over the estimator seeds before selecting a population, so the hard population is common to all seeds of that estimator.

The Lean 4.36.0 CLI verified Hidden.viaContinuation. Its two unresolved premises are a terminal lower bound for a constant prediction under remaining weights and a nonnegative initial continuation for the desired excess-loss threshold. No unconditional BitClaim is asserted.

### Terminal risk for every transcript (Leaf.lean)

Hidden.terminal computes the remaining weighted loss exactly. Subtract the count outside the unseen list from n times the prediction. The resulting count prediction has Audit.risk under the eligible-position posterior, with total weight (l+r)! times the rising factorial of a+b of order r. This includes zero eligible positions and arbitrary prior values in unseen slots. Hidden.leaf drops the nonnegative squared bias to discharge the first premise of Hidden.viaContinuation. The initial continuation inequality remains open in Lean.

## Complete local proof for the proposed statement

[Full.lean](Full.lean) starts with the exact Statement.lean from PR #1441 at adb325b. The following supersedes the interim proof-status notes above. Hidden.solved proves OpenProblem via Hidden.main and Hidden.binary. The local Lean 4.36.0 check reports only propext, Classical.choice and Quot.sound. The proposed model and the result await independent review.

The final step uses the posterior weight φ(a,b)=ab/((a+b)(a+b+1)). Its conditional expectation is unchanged by an eligible query. Put s=a+b and let r be the remaining eligible count. The variance divided by φ is r(s+r)/s. Subtracting the affine function (1+w)²r−w²(s+r) leaves (r−ws)²/s. Because s+r is constant, the affine lower bound propagates through k queries by replacing r with r−rk/t, where t is the remaining population size. Hidden.recurrence proves this identity with the unnormalized prior, including zero-weight branches. At the root take y=bm/n and w=(b−y)/(2+y). Hidden.startValue gives the binary lower constant 1/12. The existing reduction yields 1/108 and 24 simultaneously for both designs.
