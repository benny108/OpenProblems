# Exact quotient search for output-stationary quantized GEMM

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Research notes for [CS-A-ARCH-0047](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0047). [MARLIN](https://arxiv.org/abs/2408.11743) motivates the question. All costs here are analytic.

## Schedule

For a B by K input and K by N weights, keep an i by j output tile resident across K. Stream one reduction group at a time. A is the activation and accumulator width, G the group size, P the packed group width. Dense groups have (G,P)=(1,w). For complete 2:4 groups use (4,2w+3) with a three-bit position code for six patterns. L is the number of live weight entries. Load all G activations per row, including for sparse groups, and decode each live weight once per row tile. Assume ideal scalar forwarding, no extra scratch, no scale traffic, no padding on edge tiles, and no intertile reuse. We model a regime with nonbinding SRAM bandwidth.

    capacity required = A i (j+G) + P j
    HBM bits = A B (N + K ceil(N/j)) + P (K/G) N ceil(B/i)
    useful MACs = B L
    decoded values = L ceil(B/i)

The ideal roofline score is the maximum of these demands divided by their respective throughput rates. This is a schedule score, not measured runtime.

## Dominance

In a class with fixed ceil(B/i), decrease i to its first member. This preserves decode count and weight reads, while freeing space. Then choose the largest feasible j, which minimizes activation reads. The resulting tile dominates every member of its class for every positive choice of rates. For q=floor((B-1)/i)>0 the class ends at floor((B-1)/q). Jump directly to the next class and stop when one column no longer fits. There are O(sqrt(B)) candidates because either i or q is at most sqrt(B). The search requires constant auxiliary space. Tiles.lean proves the capacity rule, dominance and class endpoint. Run python3 test_tiles.py to compare against the full rectangular search.

## Shape dependence

At A=16, w=4, M=65536 bits, one HBM bit per tick, one MAC every four ticks, and one decoded value per tick, take B=3. Both square layers fit a single output tile and attain compulsory traffic.

| K=N | HBM ticks | MAC ticks | Decode ticks | Binding term |
|---|---:|---:|---:|---|
| 8 | 1024 | 768 | 64 | HBM |
| 16 | 2560 | 3072 | 256 | MAC |

The inputs to a proposed shape-independent threshold are identical. Even in this ideal regime the binding term differs. For square dimension d the compute versus memory comparison is 4 B d² versus 32 B d + 4 d². At d=8 memory always dominates in the single-tile regime, while at d=16 equality occurs at B=2. The Lean file verifies the lower bound and the two attaining tiles.

The general communication lower bound for arbitrary schedules, finite SRAM bandwidth, and hardware overlap remain separate questions.

## Communication for nonrectangular MAC orders

This section adapts the segment argument used in [Smith et al.](https://arxiv.org/abs/1702.02017). It concerns bit traffic, not elapsed time. Assume cold operands, explicit final stores, fixed uncompressed activation and accumulator width A, at least w bits per live weight, and M bits of fast storage with M ≥ 32A. Inputs are distinct indexed operands. Use the classical MAC graph with one running accumulator per output, no recomputation, no coding across operands, and no skipped live products. Each weight group must be fetched with its metadata. A group contains G=1 or 4 positions and occupies P=w or 2w+3 bits. Each transfer is at most M bits. Let J be the number of live MACs, BKN or BKN/2. Let Q be total transferred bits.

Set H=min(M,Q). End each phase as soon as transferred bits reach M, including any trailing work in the last phase if no transfers remain. Each phase transfers at most 2H bits. For Q ≥ M there are at most floor(Q/M)+1 phases, otherwise there is one. Thus phase count times H is at most 2Q. Each activation or weight used was resident at entry or read. Each updated output is resident at exit or written within the phase. In the single small phase use cold start and explicit final stores. Consequently the three projections X,W,Y of each arbitrary operation set obey A|X|, w|W|, A|Y| ≤ 3H.

For a phase with s products, s² ≤ |Y||X||W| by Cauchy-Schwarz over output fibers. A pair of products with common output is identified by the activation of the first and the weight of the second. Also s ≤ |X||Y| since an activation and output identify a product. Summing phases gives

    A² w J² ≤ 108 M Q²
    A² J    ≤ 18 M Q.

Communication.lean proves both implications from the projection budgets, coverage and phase count constraints. The trace-to-budget argument above is mathematical prose. The second term matters at very low weight precision.

### Matching construction up to constants

Take c=floor(min(M/(16A), sqrt(M/(32w)))) and i=floor(M/(8Ac)). Clip to the actual column and batch dimensions at the end. The footprint is at most 5M/8 + M/4 since G ≤ 4, c ≥ 1 and P ≤ 4A. Also i ≥ M/(16Ac). Put Q₀=AB(N+K)+(P/G)KN. As ceil(N/c) ≤ 1+N/c and similarly for the batch, the traffic beyond Q₀ is bounded by

    ABKN/c + (P/G)BKN/i ≤ 2ABKN/c.

Here P/G ≤ 2w and 32wc² ≤ M. Every schedule must pay at least Q₀/2 even when all columns share the same sparse mask, since at least K/2 activation positions per row are used. Using c ≥ min(M/(16A), sqrt(M/(32w)))/2, the excess is at most the larger of 128 A² J/M and 8 sqrt(32) A J sqrt(w/M). The two inequalities above give a conservative factor of 2306 including compulsory traffic. Thus the construction matches the order of the lower bound with no divisibility constraint on B or N.

Run python3 test_communication.py for 3,456 integer checks. The factor is a proof bound, not an empirical speedup. The construction and bound concern HBM communication only. Finite SRAM throughput and dequantization scheduling require separate timing analysis.

## Timing with finite decoding throughput

The following comparison is for the classical graph above with explicit ports. Let H and R be HBM and SRAM bits per tick, F the useful MAC rate, and D the rate of producing individual decoded values, all positive. A decoder output must be materialized or forwarded before use. A carried or reloaded decoded value occupies A bits. Each MAC consumes at least one A-bit activation port read. The upper construction budgets five A-bit transfers per MAC (activation, weight, accumulator read and write, and sparse position), four per decode (packed reads and decoded writes including metadata), plus one SRAM bit per HBM bit. The model allows serialized service at the specified rates with no extra fixed latency. No cross-MAC activation broadcast, address overhead, scale traffic or numerical conversion beyond decoding is modeled.

### Coupled lower bound

Let e=H/D and p=max(w,min(A,floor(e))). Let L be the live weights, J=BL, Z=AJ, Q the HBM bits and d the number of decoded values. All schedules have d≥L. If p=w, use the communication lower bound as is. Otherwise charge Q+pd, splitting a trace into phases at M charged units as before. In a phase every distinct live weight used must be decoded within that phase or present as an A-bit decoded value at entry or received in decoded form. Thus p times the number of distinct live weights is bounded by initial occupancy plus HBM traffic plus decoder charges. Original packed weights present at entry still require a decode. This argument assumes individual instructions are charged separately, each at most M. The same projection proof gives

    p Z² ≤ 108 M (Q+pd)².

For a lower time bound T take the maximum of the communication bound divided by H, L/D, J/F, Z/R, and ceil(sqrt(p Z²/(108M))) divided by H+pD (by H alone when p=w). The ceiling uses the integrality of charged traffic. Consequently U=HT satisfies p Z² ≤ 432 M U² since pD ≤ H when p>w. Also AZ ≤ 18 M U.

### Two schedules

Use c=min(floor(M/(16A)),floor(sqrt(M/(32p)))). Let V=BKN ≤ 2J. The common baseline of compulsory full-array reads, final stores and one decode per live weight costs at most 3U HBM-equivalent bits. Denote extra HBM and decoder charges by E, using conversion rate e per decoded value.

* For e<A, retain the output and use i=floor(M/(8Ac)) rows. The footprint bound above leaves room for one A-bit decoder result. Extra activation traffic is at most AV/c. Extra weight reads and decoding cost at most 4pV/i since the packed group costs at most 2p bits per original matrix entry and e<2p. As i≥M/(16Ac) and 32pc²≤M, this term is at most 2AV/c.
* For e≥A, p=A and c=floor(sqrt(M/(32A))). Retain c groups by c columns of decoded weights and scan all B rows, spilling partial outputs between group tiles in reduction order. Each sparse group occupies two values plus four decoded index bits. The footprint is at most 4Ac²+5Ac+4A ≤ M. Decode once. Extra activation reads are at most AV/c and extra accumulator transfers are at most 2AV/c.

Both constructions give Ec≤6Z. The floor in c implies either M≤32Ac or M≤128pc². Substitution into the respective lower bounds gives E≤3456U. For the port budget note that HBM traffic is at most 14Z (baseline traffic at most 8Z and excess at most 6Z), and d≤J. The serialized time is therefore at most (3459+23+1)T=3483T. This conservative comparison establishes matching orders within the stated port model. It makes no claim of a hardware-independent crossover or of an observed speedup.

Timing.lean checks the two excess-charge implications and the final constant comparisons. The mapping from physical operations to these hypotheses is the argument above. Run python3 test_timing.py for 4,860 small checks against explicit tile traversals. The implementation returns both time bounds and the selected schedule.

## Trace-level results for the proposed formalization

Resident.lean includes the statement submitted in [PR #3368](https://github.com/BoundlessResearch/OpenProblems/pull/3368) and three proofs under its explicit port and decoder conventions. Open it separately from the other Lean files. The proofs cover the entire Boundary conjunct and part of Tight.

* roomAnswer characterizes feasibility exactly. A new decode needs a packed and expanded group together. A MAC needs its expanded group, all live inputs and an accumulator. Their maximum suffices by alternating a decode-only frame and a computation frame for each job, spilling outputs between runs.
* coldLower counts the union of active positions across columns separately for every reduction group. Every such coordinate must enter fast storage once per row. Every weight group must appear expanded and at its first expansion must also be packed. The bounds hold for arbitrary frame order and repeated loads.
* boundaryAnswer constructs one resident frame attaining both compulsory bounds. It uses only live activations. For a score tie, minimizing HBM bits prevents redundant transfers from creating a false memory bottleneck. The proof also instantiates the dense 8 and 16 example above with SRAM rate 10,000 and rejects even an infinite-valued threshold depending only on the proposed parameters.

The remaining proof obligation is the uniform communication and timing comparison for all schedulable capacities, including nonresident traces.

## Lower bounds directly from the trace

TraceBounds.lean supersedes Resident.lean and includes the proposed statement plus all dependencies for standalone checking with Mathlib. For every legal trace, bitsLower proves bits ≥ law(w)/14 and timeLower proves score ≥ predicted/38. These are uniform analytical inequalities. Neither constant describes measured performance.

The proof works on groups. A box tracks all activation addresses, output coordinates and weight groups seen in a segment. At the original width w it tracks packed and expanded groups together, so a newly seen group requires a packed load. At an increased price p it tracks expanded groups alone and counts new decodes. Each new grouped activation coordinate is witnessed by a live input position. Projecting that position back by integer division gives its group. This permits different sparse masks in different columns.

The segment builder extends a box until its size crosses twice the capacity. A single frame adds at most one capacity. At a crossing it charges the finished box against accumulated transfers, resets to the resident frame, and carries no old work into the next segment. The reset costs at most half the finished box, giving the factor two in divideTrace. The small-box inequalities follow from the three-projection and two-projection bounds. Choosing the larger of w and the ceiling of min(A,H/D) charges decoding only when its bit-equivalent rate exceeds w. Rounding costs at most a factor two in that case.

The two remaining clauses of Tight require explicit upper-bound schedules for arbitrary feasible capacities.

## Three legal constructions

Schedules.lean extends TraceBounds.lean. The new proofs return lists of legal frames covering each required job once. A budget bounds starts of activation, output, packed weight and decoded weight residency runs, in that order. Write G for the group count here. The last two bounds are equal.

* outputPlan keeps i rows by c output columns, streams reduction groups, and visits one packed column at a time within a group. Its run budgets are B(⌊N/c⌋+1)K, BN and (⌊B/i⌋+1)GN for each weight form.
* weightPlan keeps c groups by c columns of packed and expanded weights, updating one batch row at a time. Its budgets are (⌊N/c⌋+1)BK, (⌊G/c⌋+1)BN and GN for each weight form.
* tinyPlan works at every feasible capacity. It starts each group-column pair with a decode-only frame and carries the expanded group across all rows, releasing the packed input. It uses at most one live activation per MAC, one output run per grouped job and one decode per live weight.

The quotient partitions include a possible empty last block. The upper bounds charge even these blocks. Full.lean completes the comparison.

## Complete proof for the proposed statement

Use Full.lean alone. It includes the statement from [PR 3368](https://github.com/BoundlessResearch/OpenProblems/pull/3368). BR.solution proves Tight and Boundary. The uniform comparison factor 630 is conservative. It gives no measured GPU speedup.

For small memory (M < 32A), use tinyPlan. Otherwise choose a positive width under both 32Ac ≤ M and 32pc² ≤ M (the proof only needs a width within a constant factor of the limiting scale). For traffic use p = w. For time use p = max(w,min(A,H/D)). When H/D ≤ p the output schedule uses floor(M/(8Ac)) rows. Above the cap, weight reuse avoids extra decodes. The port bound follows from at most two decodes per MAC on average and a separate bound on total bit traffic.

Local Lean axiom audit for BR.solution returned propext, Classical.choice and Quot.sound. The theorem concerns the proposed finite frame model. Main repository review is pending.
