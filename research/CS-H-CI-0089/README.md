# CS-H-CI-0089 · A matching joint lower bound in a balanced binary submodel

[Joint rates for the wider paired-text model proposed in PR 1441](Rates.md) · [Lean proof of the annotation-only floor](Floor.lean)

Bin Huang (@benny108). AI-assisted by OpenAI Codex (derivation, Lean code and checks). Research note for [C11](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0089.json), [attempt #1438](https://github.com/BoundlessResearch/OpenProblems/issues/1438). The catalogue and its §18.2 proposal are credited to Boundless Research under the [repository licence](https://github.com/BoundlessResearch/OpenProblems/blob/main/LICENSE). For the broader texts-as-treatments setting see [Causal Inference with Generative Artificial Intelligence](https://arxiv.org/abs/2410.00903).

## Observation model and estimand

Consider 2n equally weighted contexts, n positive. Each has two text variants, one with the true binary treatment feature and one without, with complementary binary potential outcomes. Both variants are evaluated. Only the extracted feature and machine label on the first variant are observed, with the second pair obtained by complementing both bits. No raw text or gold labels are available to the estimator. Treatment is defined by the feature within each pair. This assumes the variants differ causally only through that feature.

A gold pair (t,y) determines the two outcomes Y(t)=y and Y(1−t)=1−y. Thus Y(1)−Y(0) is +1 for t=y and −1 otherwise. The target is the mean of these signed contrasts. On at most g contexts the extracted feature is wrong, and on at most a contexts the annotation is wrong. Errors may be dependent. Assume g+a≤n.

## Exact worst-case absolute error

The minimax radius is (g+a)/n, twice the sum of the two context-level error fractions. The mean proxy contrast attains it. A single wrong bit changes the signed contrast by two. Two wrong bits on the same context cancel. At most g+a contexts can change sign, proving the upper bound.

For the lower bound repeat the same two observed pairs (0,1),(0,0) in each of n blocks. Allocate g blocks to feature errors and a disjoint blocks to annotation errors. In the positive world flip the allocated bit on the first context in each allocated block to obtain gold. In the negative world flip it on the second instead. Each affected block has gold sum +2 or −2 respectively. The other blocks have zero sum. The two worlds have identical observations and targets ±(g+a)/n. The triangle inequality forces at least this error for one world even for real-valued estimates, and also for randomized estimates under expected absolute loss.

This lower bound allows simultaneous, disjoint errors. It does not assert pointwise non-cancellation. It concerns deterministic representation and annotation budgets, without sampling uncertainty, learned nuisance functions or a gold validation sample. It does not settle the unrestricted C11 question or claim a proof of the full Theorem 64.

## Verification

Run Lean 4.36.0 on Joint.lean. Joint.minimax proves the unnormalized integer minimax statement for all n,g,a satisfying the budget constraint. The two explicit worlds and the universal upper bound are checked. The causal interpretation, normalization and real/randomized extension above are paper arguments. The repository CLI check passed locally. The theorem uses propext, Classical.choice and Quot.sound.

## Extension to randomized and adaptive gold audits

Keep the same finite population of N=2n contexts and let B=g+a≤N/2. An audit reveals both gold bits of one chosen context. All proxy pairs are visible initially. Allow any randomized adaptive policy with at most m distinct audits (0≤m≤N). Write R for minimax expected squared error of the **mean** contrast, over all fixed populations obeying the error budgets. This adds a validation sample to the preceding model. For the broader design-based annotation setting see [Egami et al.](https://arxiv.org/abs/2306.04746).

For B>0 put t=mB/N and q=1−m/N. Then

    (2/3) B(B+2) q / [N²(t+2)]  ≤  R  ≤  (4/N²) min{B², B² q N / [t(N−1)]}.

Use the first upper term at m=0. For B=0 or m=N the risk is zero. The bounds give the same rate uniformly, including near a census. Indeed, for t<1/2 we have q>1/2 and the first upper term is at most 30 times the lower bound. For t≥1/2 the second is at most 60 times the lower bound since N≥2. Thus even adaptive selection cannot improve the worst-case rate over choosing between no correction and a simple random audit.

### Upper bound

The signed residual D is gold minus proxy contrast. At most B residuals are nonzero and each has magnitude two. Ignoring the audits costs at most 4B²/N². Alternatively add the sample mean residual from a uniform size-m sample without replacement to the population proxy mean. It is unbiased. The inclusion probabilities m/N and m(m−1)/(N(N−1)) give variance q times the sum of squared centered residuals divided by m(N−1). That sum is at most 4B. Choose the estimator with the smaller guarantee before sampling.

### Lower bound

Give every context proxy pair (0,1). Uniformly permute g feature-eligible, a annotation-eligible and N−B ineligible marks. Independently draw P uniformly on [0,1]. At each eligible position independently conditional on P, flip its designated bit with probability P to obtain gold. This distribution is supported on valid fixed populations. If S bits flip, the target is −1+2S/N. Strengthen the auditor by revealing the mark of each visited position, even without a flip. Pad any early stop to m distinct visits. A lower bound in this stronger experiment applies to the original one.

Conditional on all earlier observations and the policy seed, the unvisited marks remain uniformly permuted. Thus the ordered marks have the ordinary without-replacement law regardless of the policy, independent of P and the sequence of Bernoulli draws used at eligible visits. In particular the number H of eligible visits has mean t. Given H=h, the observed flip count X is uniform on 0,...,h by integrating the binomial likelihood. The full transcript contributes no further P-dependent likelihood because each next index is fixed by past observations and the seed.

Given X=x, let a'=x+1, b'=h−x+1, s=a'+b', r=B−h. The posterior density is proportional to P^(a'−1)(1−P)^(b'−1). Its predictive success probability is a'/s. The remaining flip count has squared prediction risk at prediction z equal to

    (z−r a'/s)² + r a' b' (s+r) / [s²(s+1)].

This follows by conditioning on the next flip, incrementing the corresponding posterior parameter, and subtracting one from z on success. At r=0 the risk is z². Minimizing and averaging over x uses the identity sum (x+1)(h−x+1)=(h+1)(h+2)(h+3)/6 over 0≤x≤h. The result is (B−h)(B+2)/[6(h+2)]. The function (B−h)/(h+2) lies above its tangent at t, with difference (B+2)(h−t)²/[(h+2)(t+2)²]. Average over H and multiply by 4/N² to obtain the stated bound. Worst-case risk dominates this prior average.

Audit.lean verifies the predictive recursion's closed form for rational parameters and predictions, the product sum, and the cleared tangent identity. The real-valued form follows by the same polynomial identity or continuity. The adaptive sampling argument, variance calculation and minimax conclusion are paper proofs. This extension does not address raw text access, unrestricted representations or general observational confounding.
