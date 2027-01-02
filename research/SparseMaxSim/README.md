# SparseMaxSim questions and proofs

Bin Huang (@benny108), [ORCID 0009-0003-6759-8393](https://orcid.org/0009-0003-6759-8393). OpenAI Codex (GPT-6) assisted with proof design, Lean code and documentation.

This is a companion to the [bounded MaxSim approximation proof](https://github.com/BoundlessResearch/OpenProblems/pull/1958). These are resolved mathematical questions, distinct from the open simultaneous sparsity problem.

### 2.1 How much can omission change an approximate score?

In Routing.lean, dot_error and support_bound give the directional perturbation for unit-ball tokens using a maximizer for each direction. The theorem omission bounds the deviation of absolute score error from absolute signed omitted mass by the sum of directional errors and rounding errors on retained postings. Sums run over query positions, so repeated routes count with multiplicity.

### 2.2 Which postings minimize the proxy loss?

For a random single token and exact stored values, choose B directions by descending routing probability times absolute response. The theorem best checks the threshold certificate for this order, including ties. Theorem risk_tail integrates a pointwise perturbation over a probability measure using measurable routing cells and integrable losses. Theorem regret compares the selected set to **every** set of at most B postings, with excess mean absolute error at most twice the expected directional error. It does not assert that the deployed signed-response selector always realizes this allocation.

### 2.3 Can increasing resolution hurt at fixed support?

In Circle.lean a single document token lies on the horizontal axis. A query is uniform on the first quadrant of the unit circle. Partition the quadrant into K equal cells, approximate cosine by its midpoint response in the first B cells, and decode the remaining cells to zero. This directly defines the piecewise integrated loss without a tie convention at measure-zero boundaries.

For h = π/(2K), formula proves the exact risk

    (2/π) ((1 − cos(Bh)) tan(h/4) + 1 − sin(Bh)).

Theorem fixed_limit gives the limit 2/π as K grows for fixed B. Theorem unique_min proves a strict gap against **every** integer K > B for B ≥ 20, so the eventual minimizer is unique. The constant 20 is sufficient and is not claimed sharp. The proof is specific to the stipulated midpoint model.

### 2.4 When does top-k membership survive both stages?

In Routing.lean, two_margins represents exact top-k and top-L by nested finite sets. Two pairwise separation conditions at their boundaries, together with uniform score perturbations and correct shortlist sizes, imply survival and equality of the final top-k set. Internal order is not certified.

### Reproduction

Use Lean 4.36.0 and the Mathlib commit in lakefile.toml. With elan and Git available, run `sh verify.sh` from this directory. It fetches dependencies and checks both files. The accompanying log records direct Lean checks with the same pinned local Mathlib cache, treating warnings as errors. The only dependencies reported by the listed declarations are propext, Classical.choice and Quot.sound. Numerical measurements and GPU program behavior are outside these proofs.
