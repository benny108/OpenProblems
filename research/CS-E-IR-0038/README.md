# Ideal α-DCG is NP-hard at row support two

Bin Huang (@benny108), with OpenAI Codex assistance in the derivation, writing and Lean verification. AI-assisted research note for [Boundless Research CS-E-IR-0038](https://boundlessresearch.github.io/OpenProblems/data/p/CS-E-IR-0038.json). Catalogue attribution and [licence](https://github.com/BoundlessResearch/OpenProblems/blob/main/LICENSE). Pending independent review.

## Claim

For every fixed 0 < α < 1, outputting an exact ideal binary α-DCG ranking is NP-hard, even with exactly two intents per document and exactly three documents per intent. The reduction uses the full ranking and works with any strictly decreasing position discounts. In particular a polynomial-time algorithm for the catalogue's α=1/2 search task would imply P=NP.

[Liu, Chen and Yan, Theorem 3 and the discussion of row support two](https://arxiv.org/pdf/2611.10576) give hardness at three intents per document. Here we reverse the incidence roles and use a different source problem. [Holyer, The NP-Completeness of Edge-Coloring, SIAM J. Comput. 10 (1981), 718–720](https://doi.org/10.1137/0210055) proves NP-completeness of deciding whether a cubic graph admits a proper three-edge-colouring.

## Reduction and equality certificate

Let G be a nonempty simple cubic graph on 2n vertices. It has 3n edges by the degree sum. Make one intent for each vertex and one document per edge, relevant exactly to the two endpoint intents. Write q=1−α and w_j=1/log₂(j+2) at zero-based position j. Use all 3n positions.

Expand each position into two slots, both of weight w_j. An edge assigns one slot to each endpoint. Across its three appearances each vertex contributes the gains 1, q, q² in order. Hence every ranking assigns exactly 2n copies of each of these three gains. Temporarily forget which slots have to share an edge. The relaxed upper bound is

    U = 2 Σ_{b=0}² qᵇ Σ_{j=bn}^{(b+1)n−1} w_j .

Indeed, if a smaller gain occupies an earlier position than a larger one, swapping the two slots in the relaxation increases the objective by the product of two strictly positive differences. Sorting gives U. Because every gain multiplicity is a multiple of the two slots per position, neither block boundary splits a position. Thus equality requires both slots of every position in block b to carry qᵇ. No claim that a slot swap is a feasible document move is needed.

In an equality ranking, each vertex appears exactly once in each block, since it contributes each gain exactly once. Each block is therefore a perfect matching. Colour edges by block to obtain a proper three-edge-colouring. Conversely, at a cubic vertex all three colours must occur in a proper three-edge-colouring. The three colour classes are perfect matchings of size n. Concatenating them in any order attains U.

## Polynomial decision procedure given a ranking oracle

Construct the binary incidence matrix, invoke the optimizer once and check whether the three consecutive n-edge blocks are perfect matchings. In a yes instance **every** optimal permutation passes. In a no instance no permutation can pass. This test needs only the returned document indices. It never evaluates U or compares transcendental numbers. The matrix has 6n² entries, and construction and decoding are polynomial in the explicit graph size with the catalogue's list encodings. The empty graph can be accepted separately. This is hardness of the search task. The conclusion is conditional on P≠NP for nonexistence of a polynomial optimizer.

## Quantitative separation at α=1/2

Even a non-equality permutation has at least one strict inversion across distinct positions. Swapping just that inversion in the relaxation improves by at least

    δ = ln(2) / [4(3n+1) ln²(3n+1)] .

The smallest distinct gain gap is 1/4. The mean value theorem on the discount function gives the other factor, since the magnitude of its derivative decreases. Thus any non-equality ranking scores at most U−δ. Since U≤6n, an FPTAS returning a feasible ranking would also decide the colouring problem. For example set ε=1/[100(3n+1)^4]. Then 6nε<δ by ln(2)>1/2 and ln(3n+1)<3n+1. On yes instances a (1−ε) guarantee forces equality, and 1/ε is polynomial. This argument does not cover α=1, where two gain levels coincide.

## Machine-checked scope

Slots.lean proves the relaxed upper bound and its equality condition for rational discounts at α=1/2 with gains scaled to 4,2,1. Choose rational cutoffs u>v strictly separating the three weight blocks. Charge prices 2u+v, v, 0 for the three levels. In each slot its ideal level uniquely maximizes weighted gain minus price. The actual and ideal lists have the same total price by permutation. Summing proves the certificate. The Lean 4.36.0 repository CLI check passed for Slots.optimal with propext, Classical.choice and Quot.sound.

The exchange proof above covers real logarithmic discounts directly. The graph reduction, real-valued inequalities and complexity consequences are paper proofs. This file does not prove the catalogue's positive FP statement or its unconditional negation.

### Incidence-level verification

[Graph.lean](Graph.lean) is self-contained and includes the slot lemma. Its theorem Slots.Graph.certificate takes a ranked cubic incidence list. Each vertex records its three incident edge positions in strictly increasing order. The concatenated incidences must be a permutation of two copies of all positions from 0 to 3n−1. These are the conditions imposed by ranking the edges of a loopless cubic graph. Edge colours are computed from positions by the two cut points n and 2n.

The proof derives the gain multiplicities from the incidence list and shows that the sum of the weighted incident gains, scaled by four at α=1/2, is bounded by a graph-independent ceiling. Equality holds exactly when all three incident block colours differ at every vertex. The rational weight function must admit strict separating thresholds between the three blocks. The Lean hypothesis applies even beyond the last edge, where weights may simply be extended by the final weight. No within-block strict ordering is needed.

Run lean Graph.lean with Lean 4.36.0. The repository CLI check passed using propext, Classical.choice and Quot.sound. The real logarithmic weights and polynomial-time consequences remain paper arguments.

### From an edge colouring to an attaining ranking

[Colour.lean](Colour.lean) includes the preceding incidence proof. Slots.Graph.colouredRanking starts with distinct edge IDs, one triple per vertex in arbitrary order, and an incidence multiset containing every edge twice. A proper colouring assigns the three different colours 0, 1 and 2 at each vertex. Filtering the edge list by colour and concatenating the three lists gives a permutation of the input. Each colour class has n edges because its projection onto the 2n vertices counts every member twice. Mapping each original ID to its index in the concatenated order puts the three incidences of every vertex in successive blocks. The proof checks preservation of every row up to permutation and equality with the ceiling.

Lean 4.36.0 checked this direction for the rational separated-discount model with scaled gains 4, 2, 1. The arbitrary-ranking direction is proved below. This contribution does not decide the catalogue's FP proposition.

### Arbitrary rankings and the decision test

[Ranking.lean](Ranking.lean) includes both earlier directions. For each vertex, the three edge IDs must be distinct. Slots.Graph.allRanks maps IDs to their positions in an arbitrary permutation and sorts each triple. It proves that all positions appear twice globally and in strictly increasing order locally. Slots.Graph.canonical shows that the sorted triple is independent of the original order of its entries.

Slots.Graph.equivalence proves that the ceiling is attained exactly when a proper three-edge-colouring exists. Slots.Graph.optimizerTest uses only strict decrease of the rational weight sequence and a nonempty input. For **any** maximizing permutation, cut it into three consecutive blocks of n edges each. Accept exactly when every vertex meets every block. This test uses positions alone, so ties between maximizers need no special handling. On a colourable input, one permutation hits the ceiling and hence every maximizer does. Conversely, a passing permutation directly supplies the colouring.

Lean 4.36.0 checks these results in the rational incidence model. Connecting this test to the repository's real logarithmic score, bit encodings and FP predicate remains separate. No unconditional separation of complexity classes is claimed.

### Position-wise scoring over ordered fields

[Ordered.lean](Ordered.lean) is a standalone generalization of Ranking.lean. Use one file at a time. The field and order assumptions use Lean core's Grind and Std classes. Slots.Graph.dcg sums over ranking positions and then incident vertices. For a vertex with incident positions x < y < z, the counts of earlier hits are 0, 1 and 2. The resulting contributions carry factors 1, 1/2 and 1/4. Slots.Graph.scoreIdentity proves that the slot sum is exactly four times this position-wise score, so comparing rankings loses no information.

Slots.Graph.ratioTest takes a denominator sequence L with L(0)>0 and strict increase. With discounts L(0)/L(j), every maximizing order decides three-edge-colourability via the block test. Mathematically L(j)=log(j+2) has both properties, by log(2)>0 and strict monotonicity on the positive reals. The Lean file proves the general implication. It does not import Mathlib's Real.log or identify its list representation with the curated Finset model. Those interfaces and the machine-model reduction remain to be verified.

### Finite binary matrix and ranking bijections

[Matrix.lean](Matrix.lean) is standalone. Number the 3n edge documents from zero, and index intents by their position in the vertex list. Each vertex lists three distinct incident document IDs. The full incidence list contains every document twice. Slots.Graph.support proves that each document has exactly two true entries in the resulting binary matrix. Intent indices remain distinct even if two rows of the vertex list agree.

Slots.Graph.encodeOrder and decodeOrder connect bijections on Fin (3*n) with permutations of the document list. Slots.Graph.earlier identifies the number of matching positions strictly before j with the number of incident edge ranks below j. Slots.Graph.sameScore then proves equality of the matrix and incidence scores for every ranking bijection. Slots.Graph.matrixTest derives the three-block criterion directly from optimality over such bijections.

The verification uses List.finRange, filtered lengths and ordered-field sums. The curated target uses Finset.univ, cardinalities and Real.log. The exact Mathlib translation and the FP reduction are still outstanding.

### Recovering the test from output bits

[Encoded.lean](Encoded.lean) follows the [machine model](https://github.com/BoundlessResearch/OpenProblems/blob/main/Boundless/Problems/Reserve/MachineModel.lean) and [ranking encoding](https://github.com/BoundlessResearch/OpenProblems/blob/main/Boundless/Problems/Curated/IdealAlphaDcgRowSupportTwo.lean). In Slots.Graph.Wire, outSize proves that every permutation of m documents takes m(m+1)/2 bits because each ID k contributes k+1 bits. The matrix input length for r intents is 4m+2r+10+m(2r+2).

Theorem oracleTest assumes the output on this instance encodes a maximizing bijection. A Boolean decider for the function's bit language suffices to recover this ranking and apply the block test. All bit queries are fixed before any answers arrive. For m=3n and r=2n, queryBounds limits the number of queries to the encoded matrix length and each query to three times that length. No length-language queries are needed. The final examples check two orders of the six edges of K4 and the 102-bit matrix encoding. A failed block test on an arbitrary order does not rule out colourability. Optimality is essential.

This is a verified bound on query sizes and count. Formal polynomial running time for the surrounding machine and the exact Mathlib score interface remain open here.

### Deterministic bit machines

[Machine.lean](Machine.lean) imports the [repository machine model at 563ea0d](https://github.com/BoundlessResearch/OpenProblems/blob/563ea0d9cceef532a9058246be227e4aeea430ed/Boundless/Problems/Reserve/MachineModel.lean). Compile that module first with Lean 4.36.0 and make its compiled module available on LEAN_PATH. The remainder includes the preceding proofs.

Slots.Graph.Machine.fpBatch extracts a single deterministic bit machine from FP f. On each valid instance where f encodes an optimal ranking, the batch test decides three-edge-colourability. A query of length d is run with its prescribed fuel c(d+1)^k. This detail matters because a negative result can arise from fuel exhaustion. Increasing that query's fuel could change the answer.

Slots.Graph.Machine.steps counts the actual table lookups, including explicit halting instructions. For an encoded input of N bits there are at most N calls on strings of length at most 3N. The sum of the lookup counts is at most c·3^k·(N+1)^(k+1). The proof checks the returned bits against MachineModel.run. Preparing queries, resetting tapes and processing the answers still need a single-machine implementation and time bound. The Mathlib translation of the score remains separate.

### Tape footprint and ranking scans

[Scans.lean](Scans.lean) imports the same MachineModel as Machine.lean. Slots.Graph.Machine.fpScans combines the bit-machine bound with a direct scan of the unary output for each incident document. seekSpec proves that scanning until the first matching unary word yields the same index as decoding the whole ranking and looking up the document. Each lookup reads at most the length of the answer string. This remains true when the ID is absent.

For an encoded input of length N, the measured total is at most

    12 N² + 3 c 3^k (N+1)^(k+1).

The count includes one emission and one tape initialization per query bit, every machine table lookup, one traversal of the final stored tape halves per query, and the bits read by the output searches. Each transition grows the stored halves by at most two cells, which gives the factor three on machine lookups. The result is conditional on an FP function producing an optimal encoded ranking on the instance.

This accounting bounds specific operations. It does not count the internal arithmetic used to generate query indices or update counters, physical repositioning of a shared tape head, or compilation of the whole procedure to one transition table. The full single-tape time theorem and Mathlib score interface remain outstanding.

### How many vertices can violate the block colouring?

[Stability.lean](Stability.lean) proves Slots.Graph.stability for the cubic construction at α = 1/2. Scores inside Lean are multiplied by four. Choose thresholds u and v midway between the discounts on either side of the two block boundaries. Let d be half the smaller of the two boundary jumps. Write B for the number of vertices whose three incident positions fail to occupy three distinct blocks. Then the ordinary score S and relaxed upper bound U satisfy

    4 S + d B ≤ 4 U.

The proof assigns a price to each occurrence level. Replacing a slot's ideal level by a different one loses at least d in net value. An improper vertex has at least one such slot, and summing cancels prices by the permutation of levels. Lean represents d B as one charge d per improper vertex and accepts any positive margin satisfying the block inequalities.

Thus deleting the B offending vertices leaves a properly edge-coloured subgraph. For example a ranking within d/2 of U (strictly smaller loss) requires deleting at most one vertex by the bound. This is a guarantee relative to the relaxed ceiling. An optimal ranking of a graph without a proper three-edge-colouring may itself fall short of that ceiling. The logarithmic discount substitution and the graph deletion interpretation are paper deductions. This result does not settle the catalogue FP statement.

### A score threshold certifying a proper colouring

[Gap.lean](Gap.lean) strengthens the preceding example. Under the same cubic incidence and margin assumptions, Slots.Graph.doubledGap and Slots.Graph.nearCertificate give

    any improper vertex implies 4S + 2d ≤ 4U,
    U − S < d/2 implies every vertex is proper.

Assign the three blocks integer weights 1, 4 and 16. A triple sums to 21 exactly when all three blocks occur. The global sum is 21 times the number of vertices because each block has the same number of slots. Exactly one improper vertex would change this sum. Thus an improper ranking incurs at least two vertex charges. The strict threshold compares the ranking to the relaxed ceiling, which may be unattainable on a negative instance. This certificate does not prove or disprove the general FP statement.

### Explicit gap at the second block boundary

[Discount.lean](Discount.lean) removes the free margin and price parameters from the certificate. For n ≥ 1 and w(j) = log(2)/log(j+2), any improper block colouring incurs

    U − S ≥ (w(2n−1) − w(2n))/4.

Slots.Graph.logGap uses only strict increase on positive integers and the logarithm product identity there. The identity (i+4)(i+2)+1 = (i+3)² gives discrete concavity of the log denominators. Positive reciprocals then have decreasing successive drops. Thus the second boundary jump is no larger than the first. Half that jump is a valid margin at both boundaries, so doubledGap gives the displayed bound after undoing the factor of four.

For the natural logarithm this is at least ln(2)/(4(2n+2) ln²(2n+2)), by integrating ln(2)/(x ln² x) from 2n+1 to 2n+2. This last estimate is a paper deduction. The Lean proof is generic over ordered fields and logarithms satisfying the two laws. Direct Mathlib Real.log instantiation and the full FP question remain open in this development.

### Approximate optimization on the binary relevance matrix

[Approximate.lean](Approximate.lean) combines the finite matrix score identity with the logarithmic gap. Write Δ = w(2n−1) − w(2n). Both theorems use the ordinary α-DCG score at α = 1/2, with the first position indexed by zero.

* Slots.Graph.approximateMatrixTest shows that any bijective ranking within strictly less than Δ/4 of the optimum decides cubic three-edge-colourability by its three consecutive blocks. On a positive instance some ranking attains the ceiling, so an improper output contradicts the gap. On a negative instance no ranking induces a proper colouring.
* Slots.Graph.roundedMatrixTest permits optimization of an estimated score. If every ranking has absolute score error at most ε and 8ε < Δ, any maximizer of that estimate gives the same decision. The factor two in the error budget accounts for the estimates at both the returned ranking and a true maximizer.

Both results prove exactly two relevant intents per document. The Lean development uses finite lists and logarithm laws over an ordered field. It assumes the stated accuracy and optimization guarantees and does not supply an optimizer, a runtime proof or a direct Mathlib comparator result.

### Rounding individual discounts and optimizing approximately

[Perturbed.lean](Perturbed.lean) proves Slots.Graph.perturbedMatrixTest. Suppose each of the 3n position discounts differs from its logarithmic value by at most ε, with 2ε < Δ. An additive loss strictly below (Δ − 2ε)/4 **on the perturbed objective** still suffices for the three-edge-colouring decision. In particular, exact maximization permits any ε < Δ/2. No ordering assumption on the estimates within a block is needed.

The proof separates consecutive blocks using their worst possible boundary values. The new margin is (Δ − 2ε)/2. A colourable instance still achieves the perturbed ceiling. An improper ranking incurs at least two margin charges in the score scaled by four. Only actual positions must meet the error bound.

For example, nearest rounding to multiples of 2^(−b) has ε ≤ 2^(−b−1). For natural logarithms, putting x = 2n+2 gives Δ ≥ ln(2)/(x ln² x) > 1/(2x³). Thus 2^b ≥ 2x³ suffices for exact optimization of the rounded objective. This precision estimate follows on paper from the integral bound above. The Lean theorem assumes the error bound and does not implement rounding or solve the FP question.

### Sharpness on the complete graph with four vertices

[Sharp.lean](Sharp.lean) proves Slots.Graph.tetraSharp and Slots.Graph.sharpTradeoff. Order the six documents AB, CD, AC, BD, AD, BC. Each consecutive pair is a matching. Swapping BD and AD makes the middle pair AC, AD share A, so the block test fails on a colourable graph.

For any strictly decreasing discount w, put Δ = w(3) − w(4) using zero-based positions. Move these two discounts inward by ε each, leaving all others unchanged, with 0 ≤ 2ε ≤ Δ. The original order maximizes the perturbed matrix score over every bijection. The swapped order loses exactly (Δ − 2ε)/4. At 2ε = Δ the swapped order is itself optimal.

Consequently equality cannot be admitted in the joint tolerance guarantee for decoding by consecutive blocks, even on this simple cubic graph. This establishes sharpness for this decoder, without ruling out other decoding algorithms or settling FP.

### Isolating and clearing a query on a shared tape

[Reuse.lean](Reuse.lean) uses the repository MachineModel. For a query z with fuel f, pad its input with f+1 blanks on each side. Slots.Graph.Machine.frameCount proves that arbitrary data beyond those blanks changes neither the result nor the transition count. The final tape splits into the same outside data and a region of unchanged width W = length(z)+2f+2.

Slots.Graph.Machine.resetCostSpec proves that moving left to the region start, sweeping right, then sweeping left again erases the entire region and returns the head to its first cell. Each step uses the model's move operation. The reset takes at most 3(W−1) moves. Slots.Graph.Machine.withReset bounds the previous audited operations plus these reset moves over the batch by

    21N² + 3N + 9 polyBound(c 3^k, k+1, N).

Here N is the encoded matrix input length. This counts the sweeps for each prepared region. The offset is computed from tape lengths in Lean. Maintaining that counter, preparing successive regions, and compiling the controller into a single transition table still require separate proofs.

### Serial execution in one fixed blank region

[Cycle.lean](Cycle.lean) adds initialization and carries the head offset through the simulated transitions. Slots.Graph.Machine.cycleSpec starts on the first blank cell, advances f+1 cells, writes the query, retraces it while preserving its bits, runs the table, and clears the region. It returns the reference answer and the exact initial tape, including arbitrary outside cells. The charge is at most 5 length(z) + 8f + 4 per query.

Slots.Graph.Machine.sharedBatch passes the actual returned tape to the next query. For encoded input length N, one region of 3N + 2 polyBound(c,k,3N) + 2 cells suffices for the entire batch. The output checker agrees with batchTest. The charge for staging, table execution and cleanup is bounded by

    (15N + 4)N + 8 polyBound(c 3^k, k+1, N).

The charge uses f+1+2 length(z) for staging, one unit per table lookup and one per cleanup move. Query generation, counters, output storage and checking are external to this charge. The controller is still Lean recursion over lists and natural numbers. This is not yet a single compiled transition table or a resolution of FP.

### Clock and head tracking by tape markers

[Control.lean](Control.lean) replaces numerical branching inside the simulation and reset with a finite set of modes and four auxiliary tape heads. Each tick reads the current cells and moves each participating head by at most one position. One marker limits the number of simulated transitions. Another tracks displacement by moving opposite the data head. The remaining two mark sweep lengths. Reaching the timer marker returns false, as in the reference fuel convention.

Slots.Graph.Machine.fixedRun proves that after 5 length(z) + 9f + 8 ticks, the data tape is restored and the terminal mode contains the reference answer. Terminal modes remain unchanged under additional ticks. Slots.Graph.Machine.controlledBatch proves agreement with the batch checker and bounds total ticks by

    (15N + 8)N + 9 polyBound(c 3^k, k+1, N).

The data tape passes between queries. Auxiliary markers and the staged query are prepared separately for each run. Their preparation, the outer batch loop, output storage and single-tape compilation remain outside the tick count. This is a multitape simulation result.

### Initializing the controller from a delimited query

[Loader.lean](Loader.lean) supplies a finite-mode loader. Its source tape begins with f one bits, a zero delimiter and the query z. All four marker tapes start blank. The loader plants their markers, processes each fuel bit in two ticks, replaces the delimiter by a blank, copies the query and rewinds until it encounters that blank. The source cells are cleared. The proof covers zero fuel and an empty query.

Slots.Graph.Machine.bootSpec proves that 2f + 2 length(z) + 5 ticks produce the exact earlier start configuration. Slots.Graph.Machine.loadedSpec includes initialization, execution and cleanup in 7 length(z) + 11f + 13 ticks. Slots.Graph.Machine.loadedBatch proves the same batch decision and data tape restoration with a bound of

    (21N + 13)N + 11 polyBound(c 3^k, k+1, N).

The six-tape setup allows a stationary write. Each call receives its own delimited source and blank auxiliary tapes. Generating the unary time limit and query stream, recycling auxiliary tapes across calls, storing answers and compiling to one tape are still separate obligations.

### Reusing the four auxiliary marker tapes

[Recycle.lean](Recycle.lean) proves Slots.Graph.Machine.reuseSpec and recycledBatch. A single seed step prepares the four blank marker tapes. After each query, the origin and sweep heads are already at their markers. Early termination may leave the timer head short of its marker. The simulation invariant bounds the remaining distance by the original fuel f, so a rightward scan needs at most f moves and one final test.

The next query receives the actual returned data and marker tapes. The invariant permits arbitrary numbers of stored blank cells to the left of each marker. For the batch, the data tape is restored exactly and the output checker agrees with batchTest. After the one seed step the charged bound is

    (21N + 14)N + 12 polyBound(c 3^k, k+1, N).

Each call still takes a separately supplied delimited source. Generating the source, accumulating answers and compiling the outer computation to a single tape remain open.

### Writing and checking the answer tape

[Answers.lean](Answers.lean) writes each answer before the next query and rewinds the answer head after the batch. Slots.Graph.Machine.spoolSpec gives the exact stored sequence, including its trailing blank. lookupSpec proves that each document lookup returns the reference index and restores the entire tape. tapeCheckSpec composes these lookups for the three incident documents of each vertex.

Slots.Graph.Machine.answerBound proves agreement with batchTest and shows that the final tape still contains the reference answers in order. The charged bound including writes, rewinding and lookup scans is

    (27N + 16)N + 12 polyBound(c 3^k, k+1, N).

The answer tape starts with one blank per query plus a trailing blank. The lookup charge counts scanned bits and return moves. Counter arithmetic, recursive control, colour checks, query generation and single-tape compilation are outside this charge. The complete FP question remains unresolved.

### Generating bit queries from the encoded matrix

[Generate.lean](Generate.lean) reads the unary document count after skipping two length prefixes. Descending runs of tokens give the triangular output length. Starting from the empty encoding of zero, a little-endian incrementer produces the next index. Slots.Graph.Machine.generateSpec proves exact list equality with the reference queries. Counting one touch per inspected bit or new high bit, the carry cost is at most twice the number of queries.

The unary time budget starts with c marks and performs k passes, copying the previous word once per query bit plus one extra time. suppliedBoot proves that the resulting delimited source initializes the same controller. generatedSpec feeds the generated queries to the answer tape procedure and proves agreement with batchTest. Adding total source length and carry touches to the previous charges gives

    (30N + 19)N + 13 polyBound(c 3^k, k+1, N).

These are list algorithms. The charge counts emitted source bits and carry touches, without pricing intermediate copies or physical head travel. A complete single-tape compilation and the FP question remain open.

### Intermediate unary copies and head travel

[Copy.lean](Copy.lean) implements a unary expansion pass with the repository tape moves. Each copy advances the source and destination heads, then rewinds the source across a blank delimiter. A final rewind positions the destination at its first mark. For a source of m marks and r repetitions, expandSpec counts 4mr + 2r + 2 head moves, including the empty source case.

Slots.Graph.Machine.Fuel.exactWord proves that after k passes the tape stores exactly the unary word expected by the loader. Fuel.total adds the intermediate head travel to the previous batch charges. With P = polyBound(c 3^k, k+1, N), the resulting bound is

    (30N + 19)N + 13P + k(4P + (6N + 4)N).

The expansion starts from a fixed c-mark word and uses a blank destination for each pass. The count covers head moves, not loop bookkeeping or allocating and recycling these destinations. The agreement theorem connects the tape representation to the list algorithm. Single-tape compilation and the original FP question remain open.

### Finite control for a unary expansion pass

[Loop.lean](Loop.lean) replaces the repetition counters of a single expansion pass with a six-state controller over three tapes. The query itself supplies the repetition count. After each copy, the controller rewinds the source and tests for a remaining query bit. Either bit value triggers another copy. A blank ends the loop and starts the final rewinds.

Slots.Graph.Machine.Fuel.finitePass proves that for m source marks and r query bits the machine is done after (2m+3)(r+1) + (r+1) + m(r+1) + 1 ticks. The destination contains m(r+1) marks and both input tapes return to their initial configurations. The theorem includes empty queries and zero marks. Each tick can move several heads in parallel.

buildWord verifies the resulting unary word for k passes. With P as above, loopTotal bounds the earlier generatedSpec charges plus the expansion ticks by

    (30N + 19)N + 13P + k(3P + (12N + 5)N).

This replaces the per-head accounting for the expansion passes. It assumes the starting c-mark tape and one blank destination per pass. The outer pass scheduler and the single-tape implementation remain separate obligations.

### Alternating the same two unary tapes

[Scheduler.lean](Scheduler.lean) proves that the previous source can serve as the next destination without clearing it. The new source is at least as long as the stale word. The first copy overwrites all stale marks, including the equal-length case where the old delimiter remains. The two heads exchange roles at a pass boundary. The query tape is restored after each pass.

Slots.Graph.Machine.Fuel.bounded keeps the remaining pass count between zero and the fixed exponent k. fixedSchedule proves that the scheduled output is the exact unary fuel word, including k = 0 and an empty query. The schedule permits idle ticks after completion. With P as above, scheduleTotal bounds the generatedSpec charges plus the scheduled passes by

    (30N + 19)N + 13P + k(3P + (12N + 6)N).

This reuses the tapes within one query. It assumes an initial c-mark word and an empty destination for that query. The bounded pass count is represented by a natural number in Lean. Compiling these controls and the full query batch to the repository single-tape model remains open.

### Feeding scheduled tapes directly into the decision procedure

[Direct.lean](Direct.lean) connects the two scheduler outputs to the loader. The fuel head consumes unary marks until the first blank. The query head then copies the query and rewinds. directSpec proves that this produces the same working configuration as the delimited source, including zero fuel and empty queries.

directBatch uses those configurations in every query and proves equality of the batch decision and the final answer tape with the reference computation. fpDirect specializes this to an assumed FP function returning optimal encodings. Under that assumption the decision agrees with cubic three-edge-colourability. The bound for the operations charged inside directDecision is

    (27N + 16)N + 12P + k(3P + (12N + 6)N).

This count includes pass scheduling, loading, simulation, marker return and answer tape operations. It excludes constructing the query list and initial tapes, outer control and arithmetic. The theorem is conditional. It does not construct an FP optimizer or a single-tape decision table.

### Query index tape
Counter.lean extends Direct.lean. Fuel.Index.increment verifies a three-state binary counter including carry, rewind and acceptance. Fuel.Index.batch recovers the reference query list and bounds total counter transitions by five times the input bit length for the reduction. The bound excludes query copying, outer control and optimizer execution. This remains partial progress.

### Streaming reduction
Stream.lean extends Counter.lean. Index.fusion proves that issuing queries one by one preserves both the answer tape and final configuration of the batch implementation. Index.fpStream carries the extra counter cost through to the conditional colouring decision. The driver still uses a unary iteration list and high-level query assembly. No full single-tape implementation or unconditional FP separation is claimed.

### Query assembly
Copy.lean extends Stream.lean. Index.assembled verifies three scans, delimiter insertion and rewinds, restoring both supplied source tapes. Index.copiedSpec feeds the resulting tape into the scheduler and loader and proves equality with resume. Index.copyBatch bounds the scheduled scan and rewind cost by (9N+10)N. Lengths and initial tape views are supplied. Integration with the streaming driver and compilation to a single tape remain open.

### Integrated streaming driver
Integrated.lean extends Copy.lean. Index.driveEq connects copied queries to the streamed optimizer calls and preserves the answer tape and final configuration. Index.fpIntegrated includes the scan and rewind schedule in the conditional colouring bound. Supplied lengths, the padded view of the counter, iteration control and tape allocation are still high-level operations. This is a scheduled cost bound, not a complete single-tape FP result.

### Unary loop control
Guard.lean extends Integrated.lean. Index.rawIssue proves that the query reader can use the counter directly. Index.guardEq replaces recursion over the query list of units by a scan of a supplied unary tape with a fuel cap. The guard consumes one tick per query plus one final test. Index.fpGuard adds at most N+1 ticks to the conditional bound. Constructing the initial tapes, providing lengths and compiling the driver to a single tape remain open.

### Building the loop tape
Build.lean extends Guard.lean. Index.wireBuild skips the two length fields on a scratch input tape, repeatedly sweeps the remaining document markers, erases one per round and rewinds the resulting unary control tape. Index.builtLoop verifies equality with the preloaded loop for arbitrary starting configurations, including the loop cost. Construction time is separate and has not yet been added to the decision bound. Scratch input allocation and single-tape compilation remain open.

### Construction cost
Cost.lean extends Build.lean. Index.rowsTime counts 3T+4m+1 scheduled ticks for the row sweeps, where T=m(m+1)/2 and m is the document count. Index.wireBudget includes two field skips, a retreat and a final rewind and bounds the total by 10N+5 for N input bits. Index.fpConstructed adds that budget to the conditional colouring decision. Scratch input duplication, initial allocation and single-tape compilation are outside this bound.

### Scratch copy and answer tape
Scratch.lean extends Cost.lean. Index.duplicateSpec restores both copies of the input after a forward pass and two rewinds. Index.sparseLoop proves the loop gives the same result and cost starting with just one blank answer cell, including for zero queries. Index.fpScratch adds a scheduled 4N+5 ticks for duplication. The optimizer workspace, supplied lengths, outer control and single-tape compilation remain separate.

### Optimizer workspace
Space.lean extends Scratch.lean. Index.prepareSpec restores the input and allocates the optimizer data tape from an empty tape by scanning a triple input copy and the unary fuel schedule. Index.fpProvisioned includes the preparation schedule from Index.spaceCost. With p = polyBound c k (3N), this adds 18N+14+3p+k(3p+12N+6) scheduled ticks. Lengths and fuel limits are supplied. Outer control and single-tape compilation remain open.

### Input scan
Header.lean extends Space.lean. Index.readInputSpec derives the bit length N and the graph parameter n from the initial input tape with six parsing states and two natural-number counters. It restores a working copy of the input. Index.fpMeasured adds 3N+3 scheduled scan, copy and rewind ticks, with counter operations treated at the driver level. The final checker still takes the vertex list separately. Encoding the counters and outer control on a single tape remains open.

### Recovering the incident edges
Decode.lean extends Header.lean. Index.recoverSpec recovers the sorted incident triple for every vertex from the encoded matrix. Index.scoreArr and Index.colourArr establish invariance of the score and colouring predicate. Index.fpDecoded removes the separate vertex argument from the conditional decision procedure. Its cost field still excludes decoding. Single-tape compilation remains open.

### Real scores and approximate rankings

[Curated.lean](Curated.lean) imports the catalogue module for CS-E-IR-0038. The theorem `realScore` identifies its logarithmic objective with the incidence score. Theorem `fromGoal` specializes the conditional driver to the actual search statement, including its encodings. Its clock still excludes incidence decoding and outer machine compilation.

[GapSupport.lean](GapSupport.lean) factors the loss estimates from Discount.lean over the shared definitions in Decode.lean. [Robust.lean](Robust.lean) proves the following for the catalogue score at α = 1/2 on the cubic family with 2n vertices and 3n edges, n ≥ 1.

* `attainable` equates three-edge-colourability with attainment of the relaxed ceiling divided by four.
* `penalized` bounds the score of any ranking that fails the three-block test by the same ceiling divided by four minus 1/[8(2n+2)³]. The estimate follows from 1−1/t ≤ log t and log t ≤ t, applied to adjacent discounts.
* `robust` and `relative` show that the test decides colourability for any feasible permutation with additive error strictly below 1/[8(2n+2)³] or with score at least (1−ε) times optimum for ε = 1/[100(3n+1)⁴]. The test only reads the order. It does not compare logarithms.

With Lean 4.36.0, the repository's Mathlib environment and the two Boundless imports built, run in this directory with the local folder on the module search path.

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean -o Decode.olean Decode.lean
lean -o GapSupport.olean GapSupport.lean
lean -o Curated.olean Curated.lean
lean Robust.lean
```

These are partial results. The Lean proofs do not establish the full one-tape complexity reduction or settle the catalogue FP proposition.
