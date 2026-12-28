# CS-H-CI-0102 · When can a held-out audit detect a missing text feature?

Bin Huang (@benny108). OpenAI Codex assisted with design, analysis, writing and Lean verification.

[Catalogue TST-4](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0102.json) asks whether representation sufficiency is testable and what restrictions on residual effects make testing possible. This proposal studies a randomized audit motivated by [text outcomes](https://arxiv.org/abs/2503.00725), [latent textual treatments](https://arxiv.org/abs/2602.15730) and [exposure-mapping specification tests](https://arxiv.org/abs/2605.09726). The observation model, exact risk identity and proposed separation bounds below are specific to this panel design.

## Experiment and null

Train or select the representation on a separate split. Freeze it, the audit texts, their orientation, blocks and gap thresholds before collecting any audit labels. Condition on this design. Each of n distinct representation values has two distinct texts. For example, versions may differ in a predeclared semantic edit that the representation discards. Blocks group edit families across representation values. A block can contain one pair.

For each pair independently, a fair coin X selects one text. Observe the selection and a binary human label Y, with success probability p(text). Labels are conditionally independent across pairs. The function p is unknown and may have a different baseline in every pair. Both texts are known but only one is labelled. Sufficiency means that the conditional law of the binary label factors through the representation on the entire held-out panel. This is not a claim about unobserved texts or the validity of the human labels themselves.

## Testing guarantees

A randomized test can use every selection and label and the frozen panel, without access to p. Its risk is worst null rejection plus worst alternative acceptance. The two worst cases may use different worlds. The following guarantees are proved in [Full.lean](Full.lean).

* With unrestricted failure of factorization, minimax risk equals one. Even large violations are undetectable when directions vary freely by pair.
* Under an exact residual magnitude δᵢ in each pair and an unknown common direction per block, determine the exact minimax risk. The overlap expression uses a uniform mixture over block signs as a candidate least-favorable distribution. The test must work for **every** sign assignment and every admissible baseline. No prior is assumed in the definition of risk.
* When the residual magnitude is at least δᵢ with a common direction per block, establish two finite-sample guarantees. Write I for the sum of δᵢ²δⱼ² over unordered distinct pairs in the same block. At I ≤ 1/16 every test has risk at least 3/4. At I ≥ 4096 the specified weighted quadratic test must have risk at most 1/4. The numerical thresholds are conservative proof targets.

For equal gaps δ and block sizes b₁,…,bᵣ, the information is δ⁴ times the sum of bⱼ(bⱼ−1)/2. A single shared direction gives separation of order n^(−1/2). Bounded block sizes with linearly many within-block pairs give n^(−1/4). Singleton blocks contribute nothing, even for deterministic opposite labels. Unequal gaps and unbalanced blocks are included in the Lean target.

## Proof guide

The first part of Full.lean reproduces the exact statement under review in [#1436](https://github.com/BoundlessResearch/OpenProblems/pull/1436) at c28211a. This file is a standalone check of that panel model with Lean 4.36.0. Run `lean Full.lean`. The theorem `BR.solution` uses only propext, Classical.choice and Quot.sound. The official solution comparator requires a promoted target and has not verified this proof.

1. **Reduction and exact risk.** Encode assignment–label agreement as +1 and disagreement as −1. The mean of this sign equals the difference of label probabilities, independently of the nuisance baseline. Centered worlds make the assignment uninformative conditional on the signs. A threshold rule for the sign mixture has equal power on the whole block-sign orbit. Combining its worst-case error with the centered lower bound proves `exactRisk`. Independent signs in singleton blocks reproduce the null, giving `singletonRisk` and `unrestricted`.
2. **Weak signals.** Averaging over block signs gives one plus the chi-square divergence as the mean of a product of factors 1 ± δᵢ². Flipping one block sign bounds the tilted contribution of each new factor by the total squared gaps already in its block. Induction gives χ² ≤ 2I for I ≤ 1/16. The overlap bound yields `weakSignal`.
3. **Strong signals.** Let U be the sum over within-block pairs of the product of the signs weighted by δᵢδⱼ. Reject at 2U ≥ I. Its mean μ is zero under the null and at least I under the alternative. Disjoint edges have zero covariance. For an edge pair sharing index i, its covariance is at most δᵢ² times the expected weighted edge on the other two indices. A block of squared-gap mass M satisfies M² ≤ M + 2I, hence M ≤ I/40 when I ≥ 4096. Summing over ordered endpoints and allowing double counting on identical edges gives Var(U) ≤ 2I + Iμ/20. The resulting error bounds are 1/256 for false alarms and 7/32 for missed detections. Their sum is 57/256 < 1/4.

The theorem concerns this randomized design with known collision pairs and prespecified blocks. It does not address arbitrary text distributions outside the held-out panel.
