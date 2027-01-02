# Prefix allocation for tapered binary grids

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
Partial work on [CS-A-ARCH-0048](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0048),
motivated by [GoldenFloat](https://arxiv.org/abs/2606.05017v5).

Fix consecutive positive binades with normalized coordinates in [1,2].
A bin with f fraction bits stores 1+j/2^f for 0 ≤ j < 2^f. The next
bin supplies its upper endpoint. Reserve one payload for the final endpoint.
For b nonsign bits the exact capacity constraint is sum 2^f ≤ 2^b−1.
Necessity counts labels. For sufficiency place the largest blocks first.
Every previous length is a multiple of the current one, so each aligned
block has a common prefix and all possible trailing fraction bits.
The next unused word supplies the endpoint. This is a custom codebook.
It does not assume undocumented special values or biases of a named codec.

Gap.lean proves the sharp nearest-endpoint relative error test on any
positive interval over a linearly ordered field. The midpoint attains
(b−a)/(b+a) for adjacent levels a,b. Within a bin the first gap therefore
controls the maximum at 1/(2·2^f+1). For m bins the greatest achievable
minimum f is floor(log2((2^b−1)/m)) when m fits. Uniform precision attains
it. On m=2^e−1 bins the static split with b−e fractional bits attains the
same worst error, with the last exponent pattern reserved. Tapering can
still exploit surplus labels to lower weighted risk.

Run python3 taper.py. The dynamic program stores nondominated pairs of
maximum error and total mass-weighted absolute relative error at each
exact label cost. Adding a bin takes a maximum and a sum, both monotone,
so deleting dominated prefixes loses no frontier values. Samples use
exact rationals and global masses, normalized within-bin coordinates,
and no clipping. Divide weighted risk by total positive mass for a mean.
The independent enumeration covers 30 small configurations with dyadically
decaying mass by exponent. There is no continuous tail or circuit result
here. The state count can be exponential in width.
