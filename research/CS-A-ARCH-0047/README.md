# Exact quotient search for output-stationary quantized GEMM

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial result for [CS-A-ARCH-0047](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0047). [MARLIN](https://arxiv.org/abs/2408.11743) motivates the question. All costs here are analytic.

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
