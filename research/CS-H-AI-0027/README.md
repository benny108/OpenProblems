# Worst-case one-layer attention head complexity

[Sharp Parity Margins and Head Counts in Single-Layer Attention](Parity.pdf) · [Typst source](Parity.typ) · Bin Huang · [ORCID](https://orcid.org/0009-0003-6759-8393)

Sections 6–7 prove a 3·2^(n−3) head construction approaching the optimal parity margin per head for every n≥3 and contrast cap R≥17. Run `python3 grouped.py` for exact checks. Group677.lean covers the moment and coefficient bounds and the cancellation identity. The Walsh argument is on paper.

The preprint studies the bounded-value parity margin. The head-count divisibility result applies to one value-bearing position per head. Table 1 gives a three-head counterexample to that restriction in the full value model. Run `python3 three.py`, `python3 edges.py` and `python3 peak.py` for exact checks. Compile with `typst compile Parity.typ`. This supplement does not settle unrestricted universal head complexity.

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

## Sharp order when attention masses are shared across all truth tables

Fix n≥1. Choose the positive masses of every head once for all target
functions, allowing all scalar values to depend on the truth table. The
construction above already has this property. The minimum universal
head count in this regime lies between ceil((2^n−1)/n) and 2^n/m.
In particular it is exactly 2^n/n for n a power of two with n≥2. For n=1 the
construction as written uses two heads, but a single head suffices by
assigning a signed value separately to each bit and zero to the query.

For the lower bound, write the numerator of each head as a+u·x and
denominator as b+v·x by subtracting each bit-zero contribution from its
bit-one contribution. The constant b is positive. Its ratio equals

    a/b + sum_i (u_i−(a/b)v_i) x_i/(b+v·x).

For k heads the output therefore uses at most 1+nk fixed features,
including one shared constant. The feature rows must be independent.
If a nonzero linear dependence exists, negate it if necessary so some
coefficient is positive. Ask for output one exactly on positive
coefficients. The weighted sum of gaps is then strictly negative, yet
the dependence forces it to be zero. This respects the tie convention.
For powers of two n≥2, n divides 2^n, so the rounded lower bound matches
the construction. Fixed377.lean verifies the affine identity and the
dimension obstruction for the resulting feature family. The reduction
from each head to these features is given above. If the masses can also
depend on the target, the feature matrix is no longer common, so this
argument does not prove the catalogue lower bound.

## Rounding before inverse transformation

Use fast(table,dyadic=True). In this mode the second return value holds
actual mismatch values, not numerator coefficients. Query and match
values stay zero. Masses are unchanged. Let u=1+(p−1)/(n+1) be the
mismatch mass. Before the inverse Walsh transform round each transformed
coefficient times p/u to the nearest multiple of 1/L. Inversion averages
L signed terms so every recovered scalar value changes by at most 1/(2L).
Each head is a convex combination and the total gap changes by at most
1/2. Thus the original ±1 targets retain their signs. Every final value
is a multiple of 1/L², requiring at most 2 log₂ L fractional bits.

For an integer-part bound let D be the product of p through p+n−1.
After multiplication by D each transformed system and right-hand side
have integer entries bounded in magnitude by LD. The determinant has
absolute value at least one. By determinant expansion and Cramer's rule
each transformed coefficient is bounded by m! (LD)^m. Scaling by p/u
and averaging thus gives magnitude at most p m! (LD)^m + 1. Taking the
first prime above n gives O(n² log(n+1)) integer bits by Bertrand's
postulate. This is a representation bound for scalar values with exact
masses, not a floating-point softmax accuracy result.

Run python3 test_precision.py. On the same 282 tables, every dyadic
denominator divided L², every classification was correct and the largest
observed absolute gap error was 1/16.

## Choosing the attention masses after seeing the truth table

Fix a bank of B positive attention mass tables before the target is
known. A classifier may choose up to k of them per target, with arbitrary
real scalar values chosen after seeing the target. This permits all
translations of the shell construction in a single bank of B=N=2^n
tables. Repeated use of one table can be folded by adding scalar values.
Pad a selection to k distinct tables by zero values when k≤B.

For any such universal bank, put d=min(N,1+nk). Then

    2^N ≤ binom(B,k) · sum_{j=0}^d binom(N,j).

Indeed each selection gives the fixed feature family above. Shattering
any subset requires its feature rows to be independent by the same signed
dependence argument, even with ties classified as zero. Apply the
Sauer–Shelah bound and union over all selections. Bank378.lean verifies
the shattering and union steps for arbitrary finite feature families
using Mathlib and Fixed377.lean. Compile Fixed377.lean to Fixed377.olean
first. The mapping from a selection to its features is the paper
argument above.

For B≤2^(c n) with fixed positive c this forces k=Ω(N/n).
If k≤δ N/n for a sufficiently small positive constant δ, then d≤2δN
for large n. Taking base-two logarithms, the right side contributes
at most cδN + 2δN log₂(e/(2δ)), strictly below N for small δ.
Here the binomial sum is bounded by (eN/d)^d by evaluating (1+d/N)^N,
and d log(eN/d) increases through N. Together with the shell construction
this determines the optimal order among banks of size at most N.
It also applies when every token and query mass comes from a fixed
constant-size alphabet, with arbitrary real values, since the number
of tables is exponential in n. This last observation is a lower bound
only. No restriction on the bank size follows for general real masses.

### Constructive selection and certified deletion

Call bank.choose(table) for (prime, retained numerator weights, error).
Try one translation per label r, toggling coordinate r for r>0. Translate
the target by the same mask before interpolation and undo the mask on
centers afterward. XOR differences are preserved. This gives m exact
representations on distinct center cosets without changing the bank.

For a head with coefficient vector v, every subset of mismatches can
occur. At distance d its numerator is bounded between the sums of the
d smallest and d largest entries of v. Divide the larger absolute
endpoint by p−1+d and maximize over d. This is the exact largest absolute
head contribution. Delete heads in increasing order of this quantity
while the total deleted bound stays strictly below one. The triangle
inequality then preserves every label. Sorting removes the most heads
per representation under this additive certificate. This need not be
globally minimal because discarded contributions can cancel.

Run python3 test_bank.py. Across all 276 tables through three bits and
12 additional tables at four through six bits, 36 of 288 used fewer
heads than the unpruned shell construction. Every gap was checked
against its rational error certificate. For n=8 the finite union test
rules out at most eight heads for universality with B=256, and the
construction uses at most 32. The sample does not estimate a population
improvement rate. The unrestricted matching lower bound remains open.

## Exact shared-mass optima for 1 through 12 bits

The [upstream statement](https://github.com/BoundlessResearch/OpenProblems/pull/3354)
was merged. It asks about unrestricted parameters. The finite results
here are sharp only with masses fixed across truth tables.

Let N=2^n and k=ceil((N−1)/n). For n=1,...,12 take k heads and number
their token coordinates consecutively from 1 in head-major order. For
coordinate t set a=1+((t³+317t²+101t) mod 4001). Query and bit-zero
masses are one, and bit-one mass is 1+a. Let D_j(x)=1+n+sum_i a_ji x_i.
Use the N by (1+nk) matrix whose first column is constant one and
remaining entries are x_i/D_j(x). Order inputs by integer value with
the low bit first. The leading N columns have these determinant residues
modulo the prime 65521:

| bits | heads | residue |
|---:|---:|---:|
|1|1|2950|
|2|2|14192|
|3|3|55699|
|4|4|21905|
|5|7|54867|
|6|11|3806|
|7|19|35037|
|8|32|61439|
|9|57|17355|
|10|103|13918|
|11|187|64933|
|12|342|9870|

Denominators are positive and at most 13+12·4001, below the prime.
Thus a zero rational determinant would reduce to zero as well. Run
python3 tight.py with NumPy and SymPy for the elimination certificates.
The primality check uses trial division. Elimination reduces each factor
before the outer product, so all intermediate products fit signed 64-bit
integers. These finite computations are not Lean proofs.

For any target solve the leading system against 1−2f and pad unused
columns with zero. Add the constant coefficient to every value in the
first head, including the query. Each bit-one value also receives its
coefficient divided by the bit-one mass. The resulting gap realizes
the target. The matching lower bound is the fixed-feature obstruction
above. Tight382.lean derives its integer ceiling form. Run python3
test_tight.py for exact gap checks on all truth tables through three
bits and three tables per dimension from four through six (285 total).
The rank argument covers every truth table in the stated range without
enumerating them. Dense synthesis may require much more memory than
the Walsh construction.

### Extension by suffix indicators

Every certified n-bit bank above gives a bank on n+r bits with k·2^r
heads. Allocate a copy to each suffix z. In that copy replace D_j(x)
by P D_j(x)+dist(y,z), where y is the input suffix and P=65521.
For r<P multiply the chosen prefix numerators by P. Within the matching
suffix block the feature columns are unchanged. Across distinct suffixes
they vanish modulo P. For larger r use P^s>r instead of P. After cancelling
the power of P dividing the positive distance, off-block numerators
still vanish modulo P. Implement each copy's local constant column using
the numerator P^s D_1(x), not by a global constant. All these numerators
are affine and realizable with the same masses: split the positive
constant denominator term across the query and all positions, add the
nonnegative bit or mismatch contributions, and divide each numerator
contribution by its mass. The block diagonal residue matrix has invertible
diagonal blocks, so the lifted real system is surjective. In particular
for 13–15 bits this beats padding the earlier eight-coordinate shell
construction. It is an upper bound, not an optimality claim there.

## Asymptotically optimal shared banks with a two-level mass palette

Let K(d,1) be the minimum number of radius-one closed balls covering
the d-dimensional binary cube. Let S(n) be the minimum number of heads
with a single fixed set of attention masses capable of realizing all
truth tables by changing only scalar values. For n≥1 we obtain

    (2^n−1)/n ≤ S(n) ≤ 2 K(n−1,1).

The lower bound was proved above. By [Kabatiansky and Panchenko,
Unit Sphere Packings and Coverings of the Hamming Space (1988)](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=717&wshow=paper),
the optimal binary radius-one covering density (d+1)K(d,1)/2^d tends
to one. Substituting d=n−1 squeezes n S(n)/2^n to one along all integers.
This also gives the same asymptotic upper bound in the unrestricted
model. It does not transfer the fixed-mass lower bound to that model.

### From a covering to a classifier

Take any closed cover C in dimension n−1. Duplicate each center with
both possible first bits. For each input x=(b,y), pick a covering c for y.
If c=y, assign x to (1−b,c). Otherwise assign it to (b,c). In either
case the assigned center differs in exactly one coordinate i. Hence
assigned pairs (center,i) are distinct. Cover383.lean proves the
closed-to-open covering step and the density scaling identity.

For each assigned pair take one column of the original shell matrix
with prime p>n+1. Its entry on row z is p times the mismatch indicator
at i divided by p−1 plus the distance from z to the center (the entire
sum is the denominator). The only nonzero distance-one entry is on row
x. As in the original interpolation proof, the diagonal is one and the
other entries reduce to zero modulo p. Overlaps between balls cause no
problem because only one column is assigned per input.

The implementation solves with the columns divided by p. Let
δ=(n+1)/(p−1). Set query and matching masses to one and mismatch mass
to 1+δ. The denominator is δ times (p−1+distance). If w is the solved
coefficient for this pair, assign mismatch value δw/(1+δ) and all
other contributions zero. Group the columns for each center into one
head. This uses at most two positive mass levels, both at most two.

Even a single palette independent of n suffices with unrestricted real
precision. For each n the entries indicator/(n+1+δ·distance) are rational
functions of δ over the rationals. Their determinant is not identically
zero by the rational choice above. Any fixed positive transcendental δ
below one therefore works for every n. This existence argument does
not assert numerical conditioning. The code uses rational δ.

Run python3 test_cover_heads.py. The tests enumerate minimum covers
through dimension four (one center can be translated to zero), reject
an incomplete cover and check exact output gaps on 282 truth tables.
The covering theorem is an external mathematical input. The compiler
accepts a supplied cover and does not promise efficient minimum-cover
search. Neither the determinant argument nor the asymptotic theorem
has been fully formalized in Lean.

## Periodic covers with small Walsh systems

Use quotient.periodic(table) with NumPy-free Python and SymPy. The
default returns mismatch values for cover_heads.gap. For N=2^n input
rows, the following construction simultaneously gives

* at most (1+o(1))N/n shared heads with two attention mass levels,
* linear systems of order Q=O(n log n), and
* a dyadic value implementation with classification margin at least 1/2.

This strengthens the synthesis guarantee of the arbitrary-cover method.
It does not sharpen the unrestricted lower bound.

### Construction and density

Choose a power of two m≤n and set d=floor(n/m). Index the first dm bits
by pairs (g,j) with g<d and j<m, leaving any remaining bits free. Map
each input to its d block parities y and the XOR z of the within-block
indices of its set bits. Flipping (g,z) toggles parity g and resets the
index to zero. Choose a distance-exactly-one covering of the d-cube by
doubling a minimum closed cover of dimension d−1 as above. For each y,
fix its covering neighbor y' and differing coordinate g. Use (g,z)
for every input in the fiber of (y,z). The resulting centers all map
to (y',0). Periodic384.lean verifies this implication under the toggle
laws, as well as a density inequality and the final error aggregation.

The map is linear and onto. Position zero in each block controls its
parity. A power-of-two position in the first block paired with position
zero there changes one index bit without affecting parity. These pivot
positions define a section. Toggling each nonpivot bit and undoing its
image by the section gives an independent kernel basis, spanning by
elimination. Thus Q=m·2^d fibers each have L=N/Q elements. The number of
heads is at most 2 K(d−1,1)L. Relative to N/n the bound is

    [n/(dm)] · [d K(d−1,1)/2^(d−1)].

Consider powers of two with d≤b=max(4,bitlength(floor(log₂ n))).
For the smallest eligible m, d grows unboundedly since halving m would
exceed the cutoff once m>1. The first factor tends to one by division
with remainder. The second tends to one by the covering theorem cited
above. The code minimizes the bound over eligible powers, which include
the previous power-of-two shell baseline (d=1). Moreover 2^b≤max(16,
2 log₂ n), so even enumerating every subset of the closed-cover cube
costs only polynomial time in n. This avoids needing a fast oracle for
minimum covers in dimension n−1.

### Synthesis and bit size

Order the rows by quotient representative then kernel element. Order
columns by the input assigned to that center-coordinate pair, in the
same order. Each block depends only on the XOR of its two kernel
arguments because simultaneous translation preserves mismatches.
The Walsh argument above therefore gives L invertible Q by Q systems.
The rational operation count is O(NQ log L + NQ²), with O(NQ) stored
rational entries. In particular the arithmetic count is O(N n² log² n)
as n grows. The truth table itself remains exponential in n.

For the default rounded route, use the same δ as the two-level compiler.
Before inversion, multiply transformed coefficients by δ/(1+δ) and
round to the nearest multiple of 1/N. Averaging L signed coefficients
in the inverse changes each scalar mismatch value by at most 1/(2N).
Each head is a convex combination with unchanged masses. There are
at most N heads, hence error at most 1/2. Final values lie on the
1/(NL) grid. Clearing transformed denominators by the product of
p through p+n−1 bounds integer system entries by L times that product.
Determinant expansion as above gives O(Q(n log(n+1)+log Q)) integer
bits per value. Rounding before inversion avoids combining unrelated
block denominators. Exact unrounded values are available with
dyadic=False. All guarantees presume exact evaluation of the masses.

Run python3 test_quotient.py. The 297 table/layout cases checked both
exact and rounded output on every input. The maximum observed rounded
error was 23/180. Independent layout checks through n=16 cover every
input exactly once and compare head counts to the shell baseline.
For n=10 and m=4 the 1024-dimensional system splits into 64 systems
of order 16. These checks concern synthesis and do not measure inference.

### Exact optimum for shared denominators in dyadic dimensions

[Optimal386.lean](Optimal386.lean) imports the curated head model and
[Fixed377.lean](Fixed377.lean). Compile Fixed377 to Fixed377.olean first
with the containing directory on LEAN_PATH in the OpenProblems environment.
For each input dimension n = 2^r ≥ 2, the minimum universal number of heads
with denominators chosen before the truth table is exactly 2^n/n.
For example, n = 8 requires and admits 32 heads.

Subtract each head's output at the all-false input. Its residual is a linear
combination of the n bit indicators divided by that head's denominator.
All heads share one constant feature, giving 2^n ≤ kn + 1 by Shared.lower.
Since n divides 2^n and n ≥ 2, rounding forces k ≥ 2^n/n.
Shell.dyadic supplies a matching bank via syndrome centers and interpolation.
Both results were checked in Lean with only propext, Classical.choice and
Quot.sound. The unrestricted Lower permits new denominators for each truth
table, so its proof remains open. Bin Huang, assisted by OpenAI Codex.

## Adaptive continuous masses with a relative margin

Write N=2^n and the score as a sum of k terms a_i(x)=u_i(x)/d_i(x).
Each numerator is linear in the n+1 features (1,x). Fix 0<r<1.
Suppose every truth table has a representation satisfying

    |sum_i a_i(x)| > r sum_i |a_i(x)|

at every input. Allow both masses and values to change with the table.
Suppose also each denominator has max/min at most R on the cube.
For fixed r,R this already implies k = Ω(N/n), even when masses vary
continuously and individual token masses have no common positive floor.

To see this, divide each head's numerator and denominator by its minimum
denominator. The latter becomes 1 plus a sum of n nonnegative increments,
one per bit differing from the minimizing word. The increments sum to
at most R−1 since each bit can independently maximize its contribution.
Round each increment down to a multiple of r/n (n positive). The resulting
function b satisfies 1 ≤ b ≤ d and d−b ≤ r ≤ rb. The minimizing word
and the integer increments specify a dictionary of size at most

    B = 2^n binom(n + floor(n(R−1)/r), n).

This follows by counting weak compositions with a slack coordinate.
In particular log2 B ≤ 2n + n(R−1)/r. No discretization of numerators
is necessary. The per-head perturbation is at most r|a_i|, so signs
survive simultaneous rounding, including for the all-negative class.

Robust662.lean proves this sign transfer and the resulting counting bound
for any relative dictionary cover, using Bank378.lean and Fixed377.lean.
Compile these dependencies in reverse order to .olean files. The cube
cover above and the following asymptotic deduction are paper arguments.

    2^N ≤ B^k sum_{j=0}^{k(n+1)} binom(N,j).

If k ≤ c N/n with c<1/4, the log2 of the right side divided by N is
at most c(2+(R−1)/r) + 2c log2(e/(2c)). This is below one for a small
enough positive c. Thus any universal sequence with k=o(N/n) must lose
uniform relative margin or allow unbounded denominator contrast. A strict
classification gap alone gives neither uniform control. The unrestricted
Lower conjunct in the curated question remains unresolved.

## Arbitrary mass contrast via local scale selection

Keep only the relative margin assumption above. For fixed 0<r<1 we
obtain k = Ω(2^n/(n log(n+1))) with no contrast or precision restriction.
The main distinction from direct denominator clearing is that the degree
in the sign-pattern count is two, independent of the number of heads.

**Encode one head.** There are m=2n+1 positive masses including the
query, of which s=n+1 are active at any input. Put g=1+r/2. Round each
mass down to g^e with integer e, and take the least positive L such that
g^L > 2sg/r. Sort distinct exponents. Starting at zero, accumulate the
successive gaps capped at L, then store the resulting code per mass.
This gives at most A=(1+(m−1)L)^m possible code vectors. Ties are
preserved. Every pairwise gap below L is preserved exactly, and every
larger gap remains at least L, by summing the intervening gaps.

**Decode an input.** Pick the first active maximum by code, with index
j and original rounded exponent E. Keep the active terms at code
distance less than L from this maximum. Sum g to the power of minus
each retained distance to obtain c≥1. Both j and c depend only on the
code and input. Write z_j=g^(−E). The reconstructed denominator b=c/z_j
sums precisely the retained rounded terms. The true denominator d obeys

    b ≤ d ≤ g b + s g^(E−L+1) ≤ (1+r)b.

Indeed each discarded term is smaller than g^(E−L+1), and b≥g^E.
Scale.truncate verifies the sum estimate given these pointwise bounds.

**Count the classifiers.** Fix the k codes. Give head i independent
variables for the n+1 affine numerator coefficients w and all m inverse
scales z. The reconstructed score at x is

    P_x = sum_i sum_l w[i,l] z[i,j(i,x)] X_l / c(i,x),   X=(1,x).

Scale.quadratic verifies that these polynomials have strictly the
original signs under the relative margin. Allowing arbitrary real
coefficients and scales only enlarges the set counted. There are
p=k(3n+2) variables. If p>N the desired bound already holds. Otherwise
[Warren's theorem, Theorem 23 in Alon, Moran and Yehudayoff](https://proceedings.mlr.press/v49/alon16.pdf)
bounds the number of strict sign patterns of the N degree-two polynomials
by (8eN/p)^p, where e is Euler's number. Thus universality requires

    N ≤ k log2 A + p log2(8eN/p).

For fixed r, L=O(log(n+1)), hence log2 A=O(n log(n+1)). If k is at
most a sufficiently small constant times N/(n log(n+1)), the first
term is at most N/2 and the second is o(N), a contradiction. The same
argument works for r≥n^(−C) for fixed C, since L remains polynomial.
The original target permits arbitrarily small margins and asks for
Ω(N/n). Both gaps remain open.

Scale663.lean imports Robust662.lean. The encoding and Warren counting
are paper arguments. Run python3 scale.py for 8,192 exact denominator
checks on two-bit inputs with mass ratios up to 10^60.

## Parity forces cancellation even with exceptional heads

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.

Work in the exact joint-embedding Head model of the curated statement.
Let χ be +1 on even inputs and −1 on odd inputs. Write h_i=a_i/d_i for
each gap, where both functions are affine on bits and d_i is positive.
Pick any set S of m<n exceptional heads. For every other head choose at
most n−m−1 nonzero real roots b and a uniform bound E_i on the absolute
residual product of (1−d_i/b) over these roots. Then some input satisfies

    χ(x) sum_i h_i(x) ≤ sum_{i outside S} E_i |h_i(x)|.

Parity671.lean proves this statement as Margin.parity using the imported
Head and gap, with no hypothesis that masses are shared across tables.
The conclusion is existential in x for each fixed S and choice of roots.

**Proof.** Weight the cube by the positive product W of exceptional
denominators. For i in S the polynomial W h_i has degree at most m and
its parity moment vanishes. For i outside S, inserting each successive
residual factor into W h_i changes the expression by a polynomial of
degree at most m plus the number of factors inserted so far, counting
the new one. This is strictly below n. The parity moment is therefore
unchanged. Sum over heads, take absolute values on the residual side
and use positivity of W. The Lean proof implements orthogonality by
flipping an unused bit.

**Consequences derived on paper.** Suppose each nonexceptional denominator
has its own positive interval [l,u] with u/l ≤ R and R>1. Repeating
the midpoint root t=n−m−1 times gives E_i ≤ ((R−1)/(R+1))^t.
If all scalar values outside S are at most V in magnitude and every
input has signed margin at least γ>0, convex averaging gives

    γ ≤ (k−m) V ((R−1)/(R+1))^t.

One can sharpen this by choosing the t roots of the Chebyshev polynomial
T_t((u+l−2z)/(u−l)) for a nondegenerate interval. Normalize at z=0.
The polynomial now has the required product form. Since T_t(cos θ)
equals cos(tθ) and T_t((s+1/s)/2)=(s^t+s^(−t))/2, one may use
E_i ≤ 2 ((√R−1)/(√R+1))^t. For a constant denominator and t>0 use
that constant as a root. For t=0 use the empty product.

Thus even allowing m arbitrary heads, the remaining heads must pay
for a positive uniform parity margin. For instance with m=0, masses
in [1,2] and k≤2^n, unit margin requires V≥(3+2√2)^(n−1)/2^(n+1).
This is a magnitude bound, not a machine precision lower bound.
Without contrast or margin controls this does not establish Lower.

Related work includes the [single-layer head hierarchy](https://arxiv.org/abs/2609.04046)
and [parity lower bounds with post-processing](https://arxiv.org/abs/2605.12171).
The result here concerns the signed gap and the per-head residual bounds
for the curated model. No priority claim is made.

## Sharp parity margin per head under denominator contrast

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
This is a bounded-value refinement for the [joint attention model](https://arxiv.org/abs/2609.04046).
Let n≥2, m=n−1 and R>1. Each scalar value, including the query value,
is in [−1,1]. Each head's maximum denominator over the cube divided by
its minimum is at most R. For k≥1 define the signed margin per head as
the minimum over x of χ(x) times the sum of the gaps divided by k.
Put a=m/(R−1). The supremum of this margin over all k and admissible
parameters is

    P(n,R) = 2^(−m) m! / product_{j=1}^m (a+j).

The upper bound holds for every k. The supremum can be approached with
exactly 2^m heads. Strictly positive masses prevent equality. This result
does not assert optimality at smaller fixed k.

**Single-head bound.** Flip individual coordinates to put smaller masses
at zero. This preserves absolute parity correlation. Divide all masses
by the minimum denominator. Write q for query mass and b_i, b_i+w_i
for the two token masses. Then q+sum b_i=1, w_i≥0, sum w_i≤R−1 and
D(x)=1+sum w_i x_i. Use unnormalized signed sums. Let F=sum χ(x)/D(x).
Let A_i and B_i be the analogous sums restricted to bit i equal to zero
and one respectively, both signed by parity on the remaining bits.
Thus F=A_i−B_i. Integrating 1/D as the integral of exp(−tD) over t≥0 gives

    A_i = integral exp(−t) product_{j≠i} (1−exp(−t w_j)) dt.

B_i inserts the additional factor exp(−t w_i), so 0≤F≤A_i and B_i≥0.
In the signed sum of the gap, the query and zero-bit values have
coefficients qF and b_i A_i. The one-bit values have coefficients
−(b_i+w_i) B_i. They sum to zero because all values equal to one
give constant output. The absolute sum against bounded values is thus
at most twice the positive mass qF+sum b_i A_i, at most 2 max A_i.

For each t>0, log(1−exp(−tw)) is increasing and concave on w>0
(its derivative t/(exp(tw)−1) decreases). A zero factor is immediate.
Equalizing the m increments with total R−1 bounds A_i by

    integral exp(−t)(1−exp(−t/a))^m dt
    = a integral_0^1 u^(a−1)(1−u)^m du = m! / product_{j=1}^m (a+j).

The last equality follows by repeated integration by parts. If max A_i
is positive, its corresponding B_i is strictly positive by the integral,
so F<max A_i and q>0 makes the bound strict. Otherwise the correlation
is zero. Summing over heads and dividing by k times 2^n proves the claim
since the minimum signed score cannot exceed its uniform average.

**Construction.** Split the input into bit b and word z of length m.
For each m-bit center y use query mass ε/n and query value zero.
Give the first token constant mass 1−ε and value (−1)^b χ(y).
All remaining tokens have zero value, mass ε/n on a match with y and
ε/n+1/a on a mismatch. Here 0<ε<1. The denominator is exactly
1+distance(z,y)/a. Multiplying by input parity and averaging over y
turns the score into (1−ε) times the normalized alternating sum of
this reciprocal on m bits, namely (1−ε)P(n,R) for every input.

At R=2, P=1/(2^m binom(2m,m)). For unnormalized total margin γ with
values bounded by V this forces kV > γ 2^m binom(2m,m) when γ>0.
The unrestricted Lower permits arbitrary scales and no positive uniform
margin, so this does not settle that conjecture.

Peak672.lean verifies the algebraic envelope, aggregation and orbit
identity under their stated hypotheses. The integrals, extremization,
and realization by attention masses above are paper proofs. Run python3
peak.py for 756 exact input checks of the construction and 119 independent
rational mass tables with all scalar values optimized by coefficient signs.
