# Worst-case one-layer attention head complexity

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted with the construction, formalization and checks.

[Catalogue](https://boundlessresearch.github.io/OpenProblems/brief/CS-H-AI-0027.txt) · [Rajaraman, Sundaram and Tesfaye, arXiv:2609.04046v1](https://arxiv.org/abs/2609.04046v1), Definition 1, §2.3, Theorems 5 and 7 and §6.

The source gives a universal bound of 2^n and a counting lower bound of order 2^n/n². The target here proposes Θ(2^n/n) for the unrestricted joint model. This is our candidate answer. The following argument supports only the upper direction. The matching lower bound remains open. Refuting this candidate would not by itself determine the tight order.

## Equivalence of the scalar formulation

Use shared basis vectors for the 2n position-bit pairs and the query. Each head can write arbitrary log masses in its query row and arbitrary scalar values in its single value column. A common two-logit readout sends the resulting scalar sum to logit zero and zero to logit one. Conversely equation (1) folds every unrestricted model into these parameters. Strict negativity predicts one. Padding with zero values shows that universality at k means the worst minimum is at most k.

## A shell interpolation construction

Fix n≥1. Let m be the largest power of two at most n. Number the first m coordinates from 0 to m−1. For a word x define its label i(x) by the bitwise exclusive-or of the indices of its active first m bits, taking the empty sum as zero. Let c(x) be x with coordinate i(x) toggled. Then c(x) has label zero. Every zero-label center c has exactly m preimages, namely c with any one of those m coordinates toggled. This includes index zero. Thus there are 2^n/m centers, fewer than 2·2^n/n.

Choose a prime p>n and write D(x,c) for Hamming distance on all n positions. For each center c take m columns indexed by i<m with entries

    A[x,(c,i)] = p · 1[x_i differs from c_i] / (p−1+D(x,c)).

Index columns by their preimages. A diagonal entry is one. A nonzero entry at distance one forces x to be the preimage of that column. Every other nonzero entry therefore has distance from 2 through n and denominator strictly between p and 2p. Multiply the entire matrix by the product of these possible denominators, which is coprime to p. The integer matrix obtained has zero off-diagonal entries modulo p and one common nonzero diagonal residue. Its determinant is nonzero modulo p, hence nonzero over the reals. This also covers n=1 with an empty denominator product.

Solve A w = 1−2f exactly. For center c use a single head with query mass b=(p−1)/(n+1) and query value zero. At position i put mass b plus the mismatch indicator. For i<m choose the value to be p times the corresponding coefficient w[c,i] times the indicator divided by this mass. Other values vanish. The denominator is p−1+D(x,c), so summing over heads realizes the required gap simultaneously at every input. The construction uses unrestricted joint embeddings. Solving the truth-table system can be exponential in n.

This is a mathematical argument supporting the statement, not a Lean proof submission.

## Exact synthesis by Walsh blocks

Run python3 test_walsh.py with SymPy. Call walsh.fast(table) with a binary
truth table ordered by integer input, least significant bit first. Its
output has the same format as heads.synthesize.

Let N=2^n, L=N/m and C be the label-zero centers. C is a vector space
under XOR. The bit indices 1,2,4,...,m/2 carry a basis of labels. Each
remaining bit can be switched together with the unique subset of basis
indices cancelling its label. These moves are independent by their free
bits and span C by eliminating the free bits. They give the ordering in
centers, identifying C with the binary vectors of length log₂ L.

Write an input as a XOR e_i with a in C and e_i the bit flip at i<m.
For z in C set K_ij(z) to p times bit j of (z XOR e_i) divided by
p−1 plus the Hamming weight of (z XOR e_i), with the entire sum in
the denominator. The row (a,i) and column (c,j) then have entry
K_ij(a XOR c). For each i the desired table in center coordinates is

    y_i(a) = sum_j sum_c K_ij(a XOR c) w_j(c).

For each Walsh sign χ_r(a)=(-1)^(r·a) take unnormalized coefficients
by summing χ_r times the function. Translating a by c permutes C and
multiplies the sign by χ_r(c). This gives one m by m system per r,

    hat y_i(r) = sum_j hat K_ij(r) hat w_j(r).

Walsh376.lean checks this identity for finite sets with the stated
translation and sign hypotheses. For distinct indices the sign product
sums to zero by pairing terms that differ at a differing bit, while a
sign squared sums to L. Therefore applying the transform twice multiplies
by L. The block matrices are invertible since the full matrix is invertible
and the coordinate transformations are invertible. Invert each block,
transform again and multiply by p/L to obtain the same numerator weights.

The code stores O(L m²)=O(Nm) rational entries instead of N² matrix
entries. Butterflies take O(L m² log L) rational operations and the L
dense solves take O(L m³), together O(N n²). These counts exclude
integer bit complexity. They concern coefficient synthesis, not model
inference or a measured hardware speedup.

The regression suite tested all 276 Boolean tables for n=1 through 3
and one seeded table each for n=4 through 9. It verified every output
gap exactly and checked equality with the dense coefficients through
n=5. At n=9 the 512 by 512 system splits into 64 systems of order eight.
The lower bound in the proposed tight-order statement remains open.
