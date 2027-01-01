# Simultaneous prefix improvement for a full-support FP4 histogram

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial answer to [CS-A-ARCH-0050](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0050), motivated by [MXFP4-BP211](https://arxiv.org/abs/2612.50342). This is an explicit mathematical histogram, not measured MoE data. It does not establish a device instruction bound or an improvement for all distributions.

Use E2M1 in twice-value units, preserving distinct signed zero labels. Each sign has counts (512,384,288,192,128,64,32,1) in increasing magnitude order. Replicating the histogram 32 times and partitioning into blocks of 32 realizes these marginal proportions. Summing squared errors over coordinates uses only the pooled histogram.

The inverse nibble table in stored order is (0,8,1,2,3,4,5,6,7,9,10,11,12,15,13,14). Store the four bits in planes of widths 2,1,1. At full precision invert the table. At two bits use native twice-values (1,6,-3,-8) scaled by 2/3. At three bits use (0,3,6,12,-2,-4,-8,-12) scaled by 1/2. The tables specify mathematical decoders. Page padding, instruction synthesis and register budgets remain separate questions.

Run python3 check.py. The total twice-value energy is 19616. At two bits the new squared error is 29428/9, at three bits it is 977. Even the best real-valued canonical lookup has larger error at each level. In a canonical cell with mass m, sum s and second moment t, completing the square gives minimum t−s²/m. Witness.lean verifies both strict comparisons for every real-valued canonical lookup and both inverse identities on the 16 labels.

The search in planes.py fixes two scales and a weighted sum. Each 2-bit prefix is a four-element set with three possible pair refinements. Enumerate the quadruple containing the least remaining label, optimize its pairing, and recurse on the complement. Any legal hierarchical partition appears, and disjoint cells contribute additively. The search used equal weights and unit scales. After selection, optimize scales per prefix. For a fixed cell and positive scale, round its mean divided by scale to the nearest native level. Choices change only at adjacent-level midpoints. Between breakpoints the total is quadratic, so its clipped stationary point suffices. The displayed simple rational scales are deliberately rounded and certified directly. No joint scale optimality is assumed.
