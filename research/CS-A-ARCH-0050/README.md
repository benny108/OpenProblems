# Simultaneous prefix improvement for a full-support FP4 histogram

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial answer to [CS-A-ARCH-0050](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0050), motivated by [MXFP4-BP211](https://arxiv.org/abs/2612.50342). This is an explicit mathematical histogram, not measured MoE data. It does not establish a device instruction bound or an improvement for all distributions.

Use E2M1 in twice-value units, preserving distinct signed zero labels. Each sign has counts (512,384,288,192,128,64,32,1) in increasing magnitude order. Replicating the histogram 32 times and partitioning into blocks of 32 realizes these marginal proportions. Summing squared errors over coordinates uses only the pooled histogram.

The inverse nibble table in stored order is (0,8,1,2,3,4,5,6,7,9,10,11,12,15,13,14). Store the four bits in planes of widths 2,1,1. At full precision invert the table. At two bits use native twice-values (1,6,-3,-8) scaled by 2/3. At three bits use (0,3,6,12,-2,-4,-8,-12) scaled by 1/2. The tables specify mathematical decoders. Page padding, instruction synthesis and register budgets remain separate questions.

Run python3 check.py. The total twice-value energy is 19616. At two bits the new squared error is 29428/9, at three bits it is 977. Even the best real-valued canonical lookup has larger error at each level. In a canonical cell with mass m, sum s and second moment t, completing the square gives minimum t−s²/m. Witness.lean verifies both strict comparisons for every real-valued canonical lookup and both inverse identities on the 16 labels.

The search in planes.py fixes two scales and a weighted sum. Each 2-bit prefix is a four-element set with three possible pair refinements. Enumerate the quadruple containing the least remaining label, optimize its pairing, and recurse on the complement. Any legal hierarchical partition appears, and disjoint cells contribute additively. The search used equal weights and unit scales. After selection, optimize scales per prefix. For a fixed cell and positive scale, round its mean divided by scale to the nearest native level. Choices change only at adjacent-level midpoints. Between breakpoints the total is quadratic, so its clipped stationary point suffices. The displayed simple rational scales are deliberately rounded and certified directly. No joint scale optimality is assumed.

## Exact per-prefix gap

For rational finite native levels containing zero, nonnegative counts and positive total energy, gap.py computes each prefix optimum separately. Both codecs have native outputs and a common positive mode scale. No instruction budget enters this distortion comparison.

With N labels and K prefix words, a permutation induces K cells of size N/K. Conversely any such partition extends to a permutation by numbering labels within each cell. The balanced search assigns the least remaining label first to remove cell-name symmetry. For standalone coding, at fixed scale and fixed output list, nearest-level assignment has contiguous cells in sorted value order. Ties can be resolved consistently. Empty cells can be removed and cells subdivided with the same output until there are exactly K. This justifies the interval search only for the standalone side. Pruning uses the independent real centroid error on completed cells, a lower bound even with arbitrary future cells. Both searches optimize scale by adjacent-level breakpoints. Complexity is exponential and the implementation is intended for small alphabets.

Scale.lean proves a separate finite reduction for any real histogram and fixed native output assignment y. Either zero reconstruction is no worse, or the positive ratio of weighted cross moment to output energy minimizes the loss. This handles unused labels and zero output energy. It does not verify the Python implementation.

Run python3 test_gap.py. Independent enumeration of all binary assignments and all native decoder pairs agrees on 444 small optima. For the histogram above, the exact normalized penalties are 38662097/4882964905 for two bits and 33756123/3171370825 for three bits. The optimizing partitions need not nest. These are separate optima, distinct from the simultaneous feasible witness. No empirical frequency claim is made.
