# What remains detectable when two texts only approximately match?

This note extends the [randomized panel](Results.md) of [CS-H-CI-0102](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0102.json). The statement in [PR 1436](https://github.com/BoundlessResearch/OpenProblems/pull/1436) stays fixed. These are supporting results for this observation model. They have local checks and have not passed an upstream solution comparator or independent mathematical review.

## Audit and guarantees

Freeze the pairs, blocks, orientations and thresholds before labeling. Choose one text from each pair by an independent fair coin. The observed sign is +1 when the assignment bit equals the binary label and −1 otherwise. Its mean θᵢ is the marked response probability minus the control response probability. Conditional independence of the responses gives independent signs. At centered probabilities (1 ± θᵢ)/2, the assignment is an independent fair bit even given the sign. Averaging a full test over these bits yields a sign test, so a lower bound against such worlds also applies to full tests.

Allow |θᵢ| ≤ ηᵢ under the null, with arbitrary directions. For example ηᵢ = min(1, L εᵢ) for an externally supplied nonnegative distance εᵢ and slope L ≥ 0. In this extension the representation field in the original panel serves as a pair index. A smooth response law implies these constraints, but the box need not respect every cross-pair metric inequality. Lower bounds here concern the box. Under the alternative, within each block there is an unknown common sign s such that s θᵢ ≥ δᵢ, with 0 < δᵢ ≤ 1. Risk is the sum of worst false-alarm and worst miss probabilities.

Sum over unordered distinct within-block pairs. Let I be the sum of δᵢ²δⱼ², B the sum of δᵢδⱼηᵢηⱼ and T the sum of δᵢδⱼZᵢZⱼ. Reject for 2T ≥ I.

* [Robust.lean](Robust.lean) imports the unchanged [Full.lean](Full.lean). In the original rational assignment and response model, `robust` and `slopeTest` give risk below 1/4 for I ≥ 4096 and B ≤ I/8. The zero-effect null belongs to every nonnegative box, giving the original lower bound in `weakNear`.
* [Quadratic.lean](Quadratic.lean) gives the stronger sufficient condition I ≥ 2346 with B ≤ I/8 in the rational sign model. In `risk`, size is at most 584/11141 and miss probability at most 278/1451. Their sum is below 1/4.
* [Small.lean](Small.lean) proves `lowerBound`. For I ≤ 1/5 every rational randomized sign test has risk at least 3/4. The alternative witness has a fixed direction in each block and the exact target magnitudes. The thresholds are sufficient and need not be sharp.

For the upper bound, write μ = E T and M for the largest block sum of squared targets. Under the null μ ≤ B, and under the alternative μ ≥ I. Disjoint edges are independent. For edges ij and ik the covariance is δᵢ²(1−θᵢ²)δⱼδₖθⱼθₖ. Summing both orders and adding the individual variances gives bounds I + 2MB under the null and I + 2Mμ under the alternative. Since M² ≤ M + 2I, at I ≥ 2346 we have M ≤ I/34. Apply the one-sided variance inequality with margins 3I/8 and μ/2. For the lower bound, mix directions fairly and independently by block. Only even subsets of each block survive the likelihood second moment at zero. Pair their indices in order to embed them into edge sets. The second moment is at most the product of 1 + δᵢ²δⱼ² over edges, hence at most 1/(1−I) when I < 1. At I ≤ 1/5, total variation is at most 1/4. Averaging yields a fixed alternative witness.

## What can three comparisons reveal?

Let one block have caps (h,u,u) and targets (d,b,b), with 0 < h ≤ u ≤ 1, 0 < b ≤ u and 0 < d ≤ 1. Write k = min(h/u, 2d/(1+b)). The minimax risk is

    1 − max(0, 2db − 2hu + k(u² − b²))/4.

For the exact-magnitude alternative use k = h/u. The sign test uses score x(y+z)−kyz shifted by 2+k and divided by four when the bracket is positive. Otherwise use a constant test. Matching mixtures average over a common sign reversal and a swap of the last two positions. [ThreeRisk.lean](ThreeRisk.lean) proves both formulas for rational inputs and tests. [RawAudit.lean](RawAudit.lean) covers all 64 assignment and label outcomes.

* At (h,u,d,b) = (0.2,0.5,0.4,0.2) each two-coordinate restriction has risk one, yet all three together give 0.989. See [Triple.lean](Triple.lean).
* At (0.2,0.4,0.26,0.2), changing exact magnitudes to lower bounds moves the risk from 0.999 to one. See [Relaxed.lean](Relaxed.lean).

## Calibration and auxiliary bounds

[Folded.lean](Folded.lean) gives the exact upper null and lower alternative tail envelopes for increasing functions of absolute block sums, with randomized ties. This extends the [homogeneous folded-binomial comparison](https://doi.org/10.1016/j.spl.2009.01.021) to unequal means. [Weights.lean](Weights.lean) shows why unequal weights inside an absolute sum can invalidate this calibration. For weights (2,1,1), changing a permitted null sign raises the probability that all ten blocks exceed or meet threshold 2 from (37/50)¹⁰ to (19/25)¹⁰.

Other files certify components rather than a full asymptotic result.

* [Split.lean](Split.lean) constructs a deterministic partition for ordered caps and targets up to one half. [Update.lean](Update.lean) checks randomized level updates given independent finite score laws. [Detector.lean](Detector.lean) checks product tests given moment bounds.
* [Boundary.lean](Boundary.lean) bounds prediction error when the other signs in a block predict its direction. It covers deterministic caps and fair ties. For a concrete test take 512 independent blocks. Each has one comparison with cap 63/64 and target one, and 64 peers at cap and target 1/2. Reject if the first sign agrees with the peer majority in every block. Size is at most (127/128)⁵¹². The miss bound is 512 times the probability that a Binomial(64,3/4) variable falls below 32, counting half the mass at 32. Their sum is below 0.023. [check_boundary.py](check_boundary.py) uses rational arithmetic for this example and small finite checks. The checks do not establish limiting claims.

## Further results

[Power, calibration and cancellation](Power.md) gives the latest results on retaining pair identities, testing with opposite directions in a block, and the cost of calibrating at just two distributions. It includes a guide to the additional Lean modules and optional algebra checks.

## Reproduce

With Lean 4.36.0 on PATH, run the following in this directory. These two commands need only Lean Init and the Python standard library. The optional symbolic checks in [Power.md](Power.md) also use SymPy.

```sh
sh check.sh
python3 -B -S check_boundary.py
```

Each displayed axiom report uses only propext, Classical.choice and Quot.sound. The build uses a temporary search path. The source of the panel question and related text and exposure-mapping work are linked in [Results.md](Results.md). For the related problem of inferring a latent direction from noisy leaves, see [Evans et al. (2000)](https://doi.org/10.1214/aoap/1019487349).

OpenAI Codex assisted with the mathematical arguments, implementation, documentation and checks. Lean checked the indicated rational statements. No change to the original attribution, repository notices or proposed formalization is requested.
