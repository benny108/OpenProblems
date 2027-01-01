# Shared banks and nonanticipating mode selection

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted with derivation, code and checks.

Partial constructive result for [CS-A-ARCH-0046](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0046). The question cites [Jeon](https://arxiv.org/abs/2612.47260). No device traces or timing measurements are assumed here.

## Shared layout

Give each distinct address a vertex and connect every pair simultaneously requested in any supported mode. Requests for the same address are coalesced. A single-port bank can serve one distinct address per round. Therefore a zero-replay layout is exactly a proper coloring of this union graph. The minimum positive bank count on a nonempty address universe equals its chromatic number.

Consider two modes issuing pairs on three addresses. Mode one requests (0,1) then (1,2). If mode two repeats (0,1), two banks suffice. If it requests (0,2), three are necessary. Both have peak demand two. Thus mode dimensions alone require an additional rule specifying simultaneous addresses to imply a unique answer. These are abstract request traces, with no claim of realizability on a particular chip.

For a bundle, the maximum load on a bank is both necessary and sufficient in rounds by serving each bank's queue concurrently. Charge rounds beyond the first. For each pool average this charge over its bundles, then take the worst pool. In the triangle example two banks force a monochromatic edge. Its pool contributes at least 1/2. Placing addresses 0 and 1 together achieves exactly 1/2. For general finite traces, frontier enumerates each partition once by numbering blocks in first-occurrence order. Minimizing within block counts and then taking prefix minima yields the exact worst-pool optimum and a witness for every bank budget. This exponential algorithm is intended for small instances.

## Online policy

Assume a known finite distribution of shape sequences with rational masses. The installed mode set is chosen before observing any shapes. At a prefix h let W(h) be its total mass. The first layout is free. A change of layout costs a fixed number of cycles and the drain depends on the ordered pair of modes. The cycle oracle must be invariant under bank renaming. Identical layouts can keep the same naming throughout. Distinct partitions cannot become equal under relabeling. Canonicalizing each layout therefore cannot increase transition costs for nonnegative reorganization costs.

Let V(h,a) be the unnormalized optimal remaining cost given previous action a. For each observed child u, minimize W(u) times the current service and transition cost plus V(u,b) over new actions b. Sum these minima over children. A terminal prefix has zero continuation cost. Backward induction gives a lower bound for any policy because it must make one common decision for all continuations of u. Selecting the minimizing action realizes the bound simultaneously on disjoint child subtrees. Dividing the root value by root mass gives expected cycles. Terminating sequences contribute zero future cost even when other sequences continue.

Enumerate nonempty installed menus. For expected cycle counts x,y and menu sizes m,n, the normalized time difference is (x−y)+γx log₂ m−γy log₂ n. Clear rational denominators and exponentiate base two to compare integer products exactly. This can require large integers. Use rational costs and masses, nonnegative rational γ, sortable shape keys and fixed request pools. For a fixed static initial layout, restrict actions accordingly. A fixed layout chosen before the first observation requires an additional outer minimization.

Run `python3 check.py` with Python 3.10 or newer. The tests compare small cases against labeled layouts and full contingent policies, and cross-check clock comparisons numerically. They establish no physical performance claim. A device-specific issue rule and service model remain necessary for hardware predictions.
