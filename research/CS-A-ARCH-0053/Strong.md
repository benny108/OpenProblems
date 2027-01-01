# Strong hardness of synchronous Split-KV waves

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

**Claim.** For the sorted synchronous-wave, maximum-reduction model of
[CS-A-ARCH-0053](https://boundlessresearch.github.io/OpenProblems/data/p/CS-A-ARCH-0053.json)
with variable batch size and wave width, deadline feasibility is strongly
NP-complete. The Lean theorem `StackCode.strongMachine` proves the complete unary
reduction required by `StrongHard`. The NP membership argument below
is in prose. The separate binary `Gap` clause remains open in Lean.
It does not analyze dynamic LPT. The construction is for complexity
classification. The later development notes record intermediate
obligations in chronological order. The final section gives their status.

For a split k of an integer length L, k blocks of height ceil(L/k) are
formed. Write Q for the number of waves, Y for the sum of their maxima
in tile units and R for the maximum split count. Sorting blocks by
nonincreasing height minimizes Y, as the blocks above each level occupy
the fewest possible waves. The cost used below is αQ + βY plus 1+R if
R>1 and zero extra otherwise. A binary split vector certifies membership
in NP. Sort the sequence heights and accumulate multiplicities. For
a group of equal height with preceding and ending counts u and v, charge
that height ceil(v/W)−ceil(u/W) times. Neither blocks nor tiles need
to be expanded. All arithmetic has polynomial bit complexity.

## 1. Reduce the occurrence degree

Start with unary 3-PARTITION, using distinct labels even for equal
weights. See [Garey and Johnson, SIAM J. Comput. 1975](https://doi.org/10.1137/0204035)
and Garey and Johnson, *Computers and Intractability*, problem SP15.
The 3m positive weights sum to mT and lie strictly between T/4 and T/2.
List every triple of labels summing to T. A partition is exactly an
exact cover by these triples. If any label is absent, return the fixed
no instance of one tile, one slot, all coefficients one and deadline one.

For a label occurring d times, give each occurrence a separate clone
v₁,...,v_d. Replace that label in each original triple by its clone.
For every consecutive pair v_i,v_{i+1}, create two fresh elements a_i,b_i
and the two triples {v_i,a_i,b_i}, {v_{i+1},a_i,b_i}. Exactly one triple
per pair must be selected. They consume d−1 distinct clones and leave
exactly one for an original triple. Conversely, to leave clone j free,
choose the left clone for i<j and the right clone otherwise. Thus
feasibility is unchanged. Every element now occurs one to three times,
and the universe size stays divisible by three since d−1 extra clones
and 2(d−1) fresh elements were added. Call the new triples E₁,...,E_s.

## 2. Encode incidence by divisibility

Choose distinct primes p₁,...,p_s larger than 4s, and a separate sink
height 3. Give each element v one positive length w_v. For each triple
create a dummy sequence of length D_j = Σ_{v in E_j} w_v. We require

* w_v ≡ 1 mod 3, and p_j divides w_v exactly for incident triples.
* D_j is divisible by 3 and p_j but by no other chosen prime.

Assign elements in any fixed order. Let F be the product of incident
primes, at most three factors. Try w_v = F(c+3t), where c is 1 or 2
chosen for residue 1 modulo 3, and t runs from 0 through 4s. Exclude
nonincident prime divisors of w_v. For each ordered pair j,i with j≠i, enforce D_j ≠ 0 mod p_i
when assigning the **last element of E_j outside E_i**. This element
exists since the triples are distinct (the two alternatives of a
clone link differ, and different links have different fresh pairs).
All later elements of E_j are incident to i, so their contributions
modulo p_i are zero. The current element is nonincident to i, hence
3F is invertible modulo p_i. Each check forbids at most one candidate
because the 4s+1 consecutive t values are distinct modulo p_i. The
same holds for the single-element nonincidence checks. There are at
most s single checks and 3s dummy checks at this step. At least one
choice survives. The positive divisibilities follow by summing the
three incident lengths. This argument also covers overlapping triples.

## 3. Fill all but prescribed capacities

Use s+1 target heights, the primes p_j and 3. Let

    C_j = D_j/p_j,       C_sink = (Σ_v w_v)/3,
    W = 3 max_j C_j + 1,       H = 3 + Σ_j p_j,

where the maximum includes the sink. The sink quotient is integral
by the universe size and the residues. For each target height h add
W−C_h separate anchor sequences of length h, using C_h for the
corresponding capacity. Preserve all element and dummy sequences.
Sort the lengths. The total tile volume is WH because the removed
anchor volume is exactly the combined volume of the elements and dummies.

Let K be the longest sequence. Set both reduction coefficients to one,

    α = K+2,     β = (s+2)α,     M = βH + (s+1)α + K+1.

Any feasible schedule must have Y ≥ H by volume. Since M < β(H+1),
it has Y = H. Since K+1 < α it has Q ≤ s+1. Equality in the volume
inequalities

    WH = Σ L_i ≤ Σ k_i ceil(L_i/k_i) ≤ WY = WH

forces every split to divide its length exactly and every wave to be
full at one common height. In particular, every nonempty height bin
contains a positive multiple of W blocks.

An anchor of prime length h can only produce one height-h block or
h unit-height blocks. If a target height h is missing, its anchors
produce h(W−C_h) > W unit-height blocks, since h ≥ 3 and C_h < W/3.
For d missing heights this needs strictly more than d waves when d>0,
in addition to at least s+1−d present target waves. This contradicts
the wave budget. Thus each target height gets exactly one wave and
there are no other heights. All anchors stay unsplit.

## 4. Equivalence

An exact cover fills each chosen triple's free capacity with its three
elements, and the other triples with their own dummies. Send chosen
dummies to the sink. Their combined length equals the sum of all element
lengths. Assigning length L to height h uses k=L/h blocks, which is a
legal split in each case. Thus every wave fills, and reduction costs
at most K+1, meeting the deadline.

Conversely, the divisibilities restrict each element to one incident
triple and each dummy to its own triple or the sink. In a triple bin
the dummy alone would fill the remaining capacity. When it goes to the
sink, all three elements are necessary since their positive lengths
sum to exactly the required amount. The triples sending dummies to
the sink therefore form an exact cover. Projecting back through the
clone links recovers a 3-partition.

## 5. Polynomial size and verification scope

There are polynomially many triples and clones. Polynomially bounded
primes suffice. For an elementary bound take N=64(s+1)². The central
binomial coefficient C(2N,N) is at least 2^N by its product formula.
The exponent of any prime p in it is a sum of floor differences, each
zero or one, with at most floor(log_p(2N)) terms. Hence each prime
contributes a factor at most 2N, so there are at least N/log₂(2N)
primes up to 2N. This exceeds 5s since log₂(2N) ≤ 7+2s. Trial division
suffices. Each length uses at most three primes and a linear multiplier
or is the sum of three such lengths. W, the number of anchors, all
coefficients, H and M are polynomially bounded. Expanding the lengths
and writing unary integers therefore takes polynomial time. This
proves strong hardness, without a claim that the construction is small.

[strong.py](strong.py) computes the reduction, retains anchor multiplicities
and converts witnesses in both directions. The compressed checker uses
a common split within each anchor row, justified for feasible schedules
by the proof above. Run python3 test_strong.py for exact consistency checks.
The negative examples test source structure, not an exhaustive search of
all schedules.

[StrongCore.lean](StrongCore.lean) contains the proposed model followed
by the theorem `coverSchedule`. It takes a sorted batch and a bijection
from element, dummy and anchor labels to batch positions. It assumes
the prime and divisibility conditions in Section 2, the anchor capacities
in Section 3, anchor volume above W per target height, and an upper
bound K on the lengths. It derives total volume and proves deadline
feasibility **if and only if** the labelled sets admit an exact cover.
The predicate `covers` assigns each element to exactly one index and
requires each fiber to be the entire corresponding set or empty.

The checked proof factors through `ExactBins`. In the reverse direction
`forcedBins` redirects unit blocks of absent prime heights back to their
labels for counting. Each label then accounts for at least W blocks,
strictly more if absent. The total budget forces equality and leaves no
unassigned blocks. In the forward direction `fromBins` constructs the
splits and proves the wave bounds using the layer formula. Theorem
`binCover` handles both directions of the element and dummy assignment.

Theorem `primeWeights` now derives the element lengths for distinct
triples of degree at most three on a universe of cardinality divisible
by three. It assumes the prime labels have already been supplied.
The formal induction in `buildWeights` enforces a stronger local rule
than the Python compiler. When adding v, for each p not incident to v,
it avoids a zero residue for every updated incident triple sum. This
includes all closing checks in Section 2. Subsequent additions incident
to p leave that residue unchanged. The same 4s+1 candidate bound applies.
The two procedures may choose different lengths. Both satisfy the
interface used by `compileLabels`.

Theorem `labelledReduction` constructs a sorted batch, including all
anchor occurrences, from these hypotheses for a nonempty universe.
It proves equivalence with deadline feasibility for the rational
instance defined by `makeInstance`. The theorem `sizeBounds` bounds
the resulting width, number of sequences and maximum length. In detail,
for v elements, s triples and all assigned primes at most U, put
M₀ = U³(2+12s). The three bounds are respectively 3vM₀+1,
v+s+(s+1)W and vM₀+U+3.

Theorem `primeSupply` supplies s distinct primes above 4s+3 and at
most 128(s+1)² via the central binomial estimate. Theorem
`boundedReduction` indexes the triples by those primes, preserves the
degree constraint and proves feasibility equivalent to choosing a
subfamily covering each element exactly once.

Theorem `bridgeCover_iff` proves that an injective assignment of
adjacent clones to private pairs leaves exactly one external position.
Conversely, skipping any desired position via Fin.succAbove supplies
such an assignment. Theorem `cloneSelection` lifts this equivalence to
every label for any fixed selection of original triples. This step
models the pairs by their endpoint choices. Theorem
`Expansion.expandedStructure` constructs the explicit triple family
from occurrence enumerations and verifies size three, distinctness
and degree at most three. At a clone the three possible incident
triples have different tags (original, left endpoint, right endpoint).
A private element admits only the two endpoint tags. Theorem `Expansion.route` recovers one endpoint choice per
private pair from any exact cover and reconstructs a cover from
injective choices and the complementary external selection.
`Expansion.expandedCover` proves the resulting equivalence in both
directions. For d_v = n_v + 1 occurrences at each label, the expanded
universe has |V| + 3 Σ n_v elements. Thus divisibility by three is
preserved. With occurrence enumerations, nonempty V and 3 dividing
|V|, `Expansion.unrestrictedDegree` connects exact cover directly to
Split-KV feasibility without an initial degree cap.

Theorem `Triples.candidateCover` proves that the original labelled
packing predicate is equivalent to exact cover by target-sum triples.
Strict weight bounds force each bin to contain three labels. Counting
the fibers of the selected cover yields exactly m bins in reverse.
`Triples.reduction` supplies occurrence enumerations when every item
appears and proves infeasibility of the fixed one-tile instance for
the missing-item branch. It yields an instance with feasibility
equivalent to packing for every valid input.

The Lean enumeration takes the image of all ordered label triples,
then filters for cardinality three and the target sum. Theorem
`Triples.mem_candidates` proves exact membership, including for
distinct labels of equal weight. For N = 3m items,
`Triples.candidateBound` bounds the number c of candidates by N³.
Theorem `Triples.incidenceCount` counts 3c incidences. When every
item occurs, the construction therefore uses 3c − N private pairs,
and its prime label count s satisfies s + 2N = 7c and s ≤ 7N³.
These bounds are included in `Triples.reduction`.

Theorem `Triples.boundedOutput` bounds the entire unary output length
by 26 + outputLimit(9N³, 7N³). The first argument bounds the expanded
universe size N + 3(3c − N), the second bounds s. The polynomial
`outputLimit` substitutes these bounds into the row and width estimates
and the unary encoding cost `wire`. This includes all five rational
fields (integer numerators, unit denominators) and their delimiters.
The fixed negative instance takes exactly 26 bits.

The enumeration bound counts tuples. It does not bound the cost of
deduplication or verify a uniform three-stack machine and its running
time. The full `StrongHard` proposition remains open in Lean.

## Verified machine components

`StackCode.compile` translates top-symbol actions, sequencing and
guarded loops into the specified three-stack machine. Each action
and each guard test costs one transition, including the final false
test. Sequencing uses the next instruction as the exit address.
`StackCode.correct` proves that a terminating run within the input
budget satisfies the original fixed-clock predicate, since the halt
state preserves all stacks. `StackCode.readField_run` consumes one
unary field, pushes its n marks onto stack 1 and preserves stack 2
and the input suffix in exactly 2n + 2 transitions. The remaining
reduction program and its total transition bound are still required.

`StackCode.lookup_item` reads a labelled weight without consuming the
input. Stack 0 holds the original word, stack 1 holds unary(i+2)
followed by an arbitrary suffix, and stack 2 starts empty. The two
leading fields are m and the target. The routine replaces the index
by unary(item i), preserving the suffix and restoring stacks 0 and 2.
For p bits preceding a field of value n at zero-based field index j,
`lookup_run` counts 4(p+n)+j+3 transitions. This is at most five times
the input bit length for every valid index. The bound excludes setting
up the index and processing the returned weight.

For three distinct labels with weights x, y, z and target T,
`StackCode.candidate_run` verifies the membership test on prepared
fields. Stack 0 starts with the three unary weights, stack 1 with
a false delimiter and stack 2 with unary(T). The routine consumes
these fields, returns the membership bit on stack 0, preserves the
two suffixes and empties stack 2. With S = x+y+z the exact cost is
2S + 2 max(S,T) + 10, at most 6T + 10 by the item bounds. Index
enumeration, distinctness checks and staging the fields from indexed
reads are separate from this cost.

`StackCode.testIndices_run` now includes all four indexed reads and
field staging. For three distinct in-range indices, stack 1 starts
with unary(k), unary(j), unary(i) and an arbitrary suffix. Stack 0
holds the original input of L bits and stack 2 is empty. Each retrieved
weight is prepended to stack 0, so the next read increases its offset
by one. The target is then field 4 (zero-based). Within 46L + 55
transitions the program returns the candidate bit above the original
input, leaves only the suffix on stack 1 and empties stack 2. This
bound covers one query, excluding generation of the index stream.

`StackCode.batch_run` processes a framed query stream, appending each
answer behind the remaining frames and a false sentinel. It restores
the input and returns the answer bits in order. The specification
`queries` lists all ordered distinct triples. By `queries_cover` the
positive answers represent precisely the candidate sets, with all six
permutations retained. For N items and L input bits, `fullBatch`
bounds the evaluator by N³(46L + 60 + 4(N³(3N+1)+1)) + 1 transitions.
This includes saving each result. Stack 1 must already contain the
framed list. Its mathematical enumeration uses Finset.toList and
does not yet supply a stack program generating that list.

`StackCode.build_run` generates a different, canonical stream directly
from the original input with both work stacks empty. It copies the
leading m field, forms N = 3m and nests three countdown loops.
Each iteration prepends its output. The resulting frames have
0 ≤ i < j < k < N in ascending (k,j,i) order, with indices encoded
as k,j,i for the evaluator. The input is restored and stack 2 is empty.
Writing C(n,c) = 6n + 6 + n(c+2) + 2, the transition bound is
6m + 5 + N(C(N,C(N,24N+28))+2) + 2. This quartic bound covers
generation alone. Theorem `framed` identifies those bits with the input format of
the evaluator, and `canonical_cover` proves that the positive frames
represent precisely the candidate sets.

Theorem `flags_computed` verifies a single compiled machine under the
original fixed-clock predicate. Starting from the raw input of length
L and two empty work stacks, it writes a false delimiter, the ordered
membership bits and the original input to stack 0. The explicit cost
bound is scanCost(m,L) + 4N³ + 6, dominated by (L+2)^14. The latter
is a convenient clock, not a tight bound. This machine computes the
candidate flags. Converting those flags into the encoded scheduling
instance remains to be implemented on the stacks.

`StackCode.canonical_unique` and `members_inj` exclude duplicate
sets in the increasing stream. For a label v, the incidence mask
marks the triples containing v. With Q queries, `degree_run` scans
the candidate bits and a prepared incidence mask in lockstep in
2Q + 1 transitions. It consumes both streams and leaves the raw
input and the exact unary count of candidate sets containing v.
If that count vanishes, `reject_run` proves that packing is impossible
and returns the fixed negative instance in an additional 2L + 5
transitions. Positive counts pass through the guard unchanged.
This is a per-label routine. Mask generation and repetition over
all labels are outside the proved transition count.

`StackCode.countLabel_run` includes mask generation. Stack 0 starts
with unary(N), unary(v), the canonical candidate flags and the raw
input. Both other stacks start empty. Three nested counters compare
each triple's indices to v and push the disjunction of the equality
bits. Theorem `aligned` proves the resulting order matches the flags.
The routine consumes the flags and mask, preserves the raw input
and returns the unary degree on stack 2 in at most countCost(N)
transitions, a quartic polynomial. Theorem `countReject_run` includes
the zero-degree branch. Preparing this layout and repeating for
every label are separate steps.

`StackCode.degrees_run` iterates over all N labels using a reusable
candidate stream. Each flag is prefixed by a true bit and a false
sentinel ends the stream. The scan logs both the candidate bit and
its conjunction with the incidence mask. Rewinding restores every
candidate bit while pushing one mark per hit. Starting with two unary
copies of N followed by the framed flags and an arbitrary suffix,
the routine preserves the second copy and framed data, prepends all
unary degrees in label order to stack 1 and empties stack 2. Its
bound N(degreeCost(N)+2)+2 is quintic. The framing conversion is verified by `prepare_run`.

`StackCode.census_computed` composes generation, evaluation, framing,
counting and export under the original machine predicate. Starting
with only the raw input, the machine outputs all unary degrees, unary(N),
the framed candidate bits and the raw input, in that order.
The clock (L+2)^16 dominates the explicit transition count.
Theorem `degreeWord_length` gives the exact size of the degree prefix:
N + 3c bits for c candidate sets, since every candidate contributes
one mark to each of its three labels and every label has one delimiter.
This output is an intermediate representation for the reduction.

`StackCode.preprocess_computed` checks all degree fields with the
same fixed clock (L+2)^16. The scan transfers each positive field
to a temporary stack and stops at an empty field or the end. It
restores the transferred fields before dispatch. Theorem
`missing_computed` proves both the machine output and the feasibility
equivalence for the branch where some label has no candidate. That
branch writes the fixed negative instance. By `continues_iff` the
other branch retains the census precisely when every label belongs
to some candidate. This condition alone does not imply a packing.
The remaining machine must construct the scheduling instance for
this latter branch.

For inputs with all degrees positive, `StackCode.censusLabels_run`
computes the expanded label count from raw input while retaining
the framed candidate data and all degrees. The routine credits seven
marks per positive flag, rewinds the flags, then removes two marks
per item. This costs 5N + 7Q + 7 transitions after the census for
Q increasing triples. Theorem `labelExpansion` identifies the result
7c − 2N with c + 2 Σ_v (d_v − 1), counting each original candidate
and both alternatives for every private pair. It counts the required primes without enumerating them.

Theorem `StackCode.routed_computed` combines both paths under one
clock (L+2)^16. A missing item causes the fixed negative output.
Otherwise the output is the unary label count, degree fields, item
count, framed flags and raw input. The continuation theorem
`strong_of_live` proves that a uniform program consuming the positive
degree layout on stacks 0 and 1, returning a feasibility-equivalent
encoded instance with empty work stacks within (L+2)^d steps, suffices
for StrongHard with exponent max(16,d)+1. Its program hypothesis
remains to be discharged.

The deterministic selector `primeList s` scans through 128(s+1)²,
filters by trial division and the strict lower bounds 3 and 4s,
then takes the first s survivors. Theorems `trial_spec`,
`primeList_sorted` and `primeList_spec` certify primality, strict
order and exact cardinality, including the empty request.
`Triples.reduction` now specifies this exact label set on its
constructed branch. The Python implementation stops after s primes
and tests divisors through the integer square root. The Lean selector is executable.

`StackCode.nondivisor_run` tests whether p mod d is nonzero for a
positive unary divisor d in at most 7p + 2d + 6 transitions. Each
dividend mark transfers one divisor mark to stack 2. An exhausted
divisor is refilled from that stack. The amortized bound charges
two transitions per outstanding remainder mark. The routine consumes
both fields and restores the scratch stack.
`StackCode.primeTest_run` loops over divisors 2 through n−1 for n ≥ 2,
preserves the tested field and pushes the exact trial bit. Its bound
is 23n² + 49n + 12 transitions. For positive s and H = 128(s+1)², `StackCode.collect_run` takes
the three unary fields H − 4s, 4s and s above an arbitrary suffix.
It tests candidates in descending order and prepends each accepted
field, yielding increasing order. Theorem `scanWord_pool` identifies
the entire resulting list with the bounded pool. The machine then
captures exactly s fields, clears the unused tail and restores the
selected fields above the original suffix. Both scratch stacks end
empty. The bound `poolCost` is cubic in H. Theorem `bounds_run` constructs the two additional fields
from s using the identity H − 4s = (252 + 128s)s + 128.
The quadratic-field program uses fixed-size pushes within nested
countdown loops. Theorem `makePrimes_run` consumes only the unary
count above an arbitrary suffix and prepends its prime list.

Theorem `primeStage_computed` verifies the combined machine from raw
input. A missing label still yields the negative instance. Otherwise
stack 0 receives the primes in increasing order followed by the count,
degree fields, framed flags and raw input. The explicit transition
bound in `primeStage_run` is dominated by the loose clock (L+2)^241.
This stage supplies the labels. Constructing the weighted rows and
encoding the scheduling instance remain to be verified on stacks.

The deterministic indexing used by `StackCode.orderedReduction`
retains positive queries in (k,j,i) order. Each item's clone order
is the subsequence containing that item. Original edges precede
bridge edges, which are ordered by item, adjacent pair and endpoint
(false before true). Theorem `rank_pair` matches each edge to the
prime of the same rank. The two lists have equal length and no
duplicates. The resulting assignment admits bounded weights and
a sorted batch whose feasibility is equivalent to packing.
This verifies the indexing mathematically. Stack instructions for
the assignment and weight construction remain to be supplied.

Theorem `StackCode.assigned_lookup` verifies that a zero-based edge
rank retrieves its assigned prime from the actual prime-stage output
while preserving the table and its suffix. The unary multiplication
routine copies the second operand once per unit of the first.
`vertexProduct_run` folds these lookups and multiplications over a
prepared framed list of incident ranks, starting at one. At most
three distinct incident edges contribute, so the product is at most
H³ for H = primeLimit(s). The transition bound includes repeated
table reads and accumulator updates.

### From incidence bits to a vertex product

For s ordered edges, supply their incidence bits in reverse order.
A unary countdown gives the zero-based rank after each decrement.
On a set bit the machine copies that rank into a framed record,
restores the countdown and prepends the record to the accumulator.
Descending traversal therefore produces increasing ranks, including
a correctly framed zero when the first edge is incident. The prefix
invariant in `scanRanks_run` bounds the scan by s(4s+9)+1 transitions.
`maskProduct_run` composes this scan with the product routine and
preserves the prime table and continuation. Generating the masks
from the input and choosing the weight multipliers remain open.

### Computing incidence without materializing the expanded triples

For a clone (v,i), compare v with the three entries of each accepted
canonical query. Mark only the zero-based i-th positive comparison.
The absence of duplicate queries makes this selection agree with
the owner in the expansion (`markHit_spec`, `baseMask_spec`). A private
vertex instead has an all-zero prefix. Each bridge then supplies two
bits. A clone checks each endpoint, while a private vertex repeats the
bridge equality bit twice. `maskBits_spec` proves equality with the
full incidence vector in edge order.

Given framed comparison bits and a valid unary occurrence index,
`hitCode_run` emits the reversed prefix in exactly 3n+1 transitions
for n comparisons. Consuming the final unary delimiter disables all
further hits without changing the output length. The comparison tape
and bridge suffix still need machine constructors before this can
be composed end to end with the rank scanner.

### Constructing the comparison tape

Starting with the vertex index and the flagged query deck, the machine
generates membership bits for all canonical queries. During the reverse
pass it restores every flag but emits a framed membership bit only for
accepted queries. Reversing the traversal and prepending each record
keeps their original order. The input deck survives unchanged and the
scratch stack ends empty (`compareBody_run`, bounded by compareCost).
The number of positive bits equals the degree (`comparisons_count`),
so every clone index is valid. On that tape `cloneSelect_run` produces
the reversed original-edge portion of the incidence vector.

### Composing comparison and selection on three stacks

The clone index starts below the comparison tape on stack one.
Stashing the framed tape in reverse above a delimiter on stack zero
exposes that index. The machine moves it to stack two and restores
the tape in its original order. Reflecting the selector exchanges
stacks zero and two without changing its transition count. Selection
now places the reversed prefix directly above the original vertex
and query deck, empties stack two and leaves the continuation behind
a delimiter on stack one. For a private vertex the counter starts
empty, so the same reflected selector emits only zeros.

With N = 3m, the respective bounds are compareCost(N) + 11N³ + 8
and compareCost(N) + 3N³ + 1 (`clonePrefix_run`, `privatePrefix_run`).
These include all tape rearrangements. The bridge bits and the
subsequent routing to the product routine remain to be implemented.

### Bridge scan and product

Give each item of degree d a row of d bits. The chosen vertex marks
its own position in its item’s row, with all other positions zero.
For a clone, each adjacent pair supplies the two endpoint indicators.
For a private vertex, repeat the left bit instead. This gives precisely
the bridge part of the expansion by `bridgeBits_spec`. The machine
retains the previous bit on top of the output stack and discards it at
each row boundary. A singleton row contributes no pair.

For positive degrees, `completeMask_run` uses exactly 2D + 3m + 1
transitions, where D is the unary degree table length including its
row delimiters. The reversed original-edge prefix sits underneath
the emitted bridge bits. After removing one separator, the resulting
stack layout feeds the rank scanner directly. `linkProduct_run`
proves the final product and preservation of the prime table.
Its inputs still require construction of the site rows and placement
of the prefix, degree table and label count on the indicated stacks.

### From two offsets to the incident prime product

Let L be the total degree before the selected row plus the zero-based
slot in that row. Let R count the remaining slots in the row and all
subsequent rows. Both vertex types have a valid slot when all degrees
are positive. Splitting the ordered rows at the selected item proves
that the site tape is exactly L zeros, one set bit and R zeros. In
particular L + R + 1 is the sum S of the degrees.

Given unary R followed by unary L, the machine prepends the right
zeros, the set bit and then the left zeros in 2S + 2 transitions.
It preserves the original-edge prefix on the third stack. The theorem
`siteProduct_run` composes this construction with the bridge scan and
prime product. Constructing the two unary offsets from the degree table
and arranging the remaining input stacks are still separate obligations.

### Locating a site from the degree table

Read the row number and the slot as two zero-based unary indices.
For each preceding row, transfer all its marks into the left count.
In the target row, consume one mark per slot before the target,
skip the target itself, and start a new count. The residual row
may be empty. Process it before the loop over later positive rows
so that its delimiter cannot be mistaken for the table terminator.
The resulting counts on stack two are R then L. Reflecting the site
constructor leaves the original-edge prefix underneath untouched.

For total degree S and N = 3m rows, `offsets_vertex` takes exactly
2S + 3N + 3 transitions. Including delimiter removal and site
construction, `locateSite_run` takes 4S + 3N + 6. The composed
`degreeProduct_run` now needs no supplied offsets. It still expects
two copies of the delimited degree table, the label count, prime
output, vertex indices and reversed original-edge prefix in the
specified layout. Preparing this layout remains a separate step.

### Reusing a single degree table

On the positive-degree branch, a zero-length row marks the end of
the table. The machine copies each unary row to both auxiliary
stacks, then replays the rows from each in reverse order. A separate
delimiter protects each pre-existing continuation. The resulting
two tables retain the original order and their own end markers.
For S marks and N rows, `twinRows_run` costs 3(2S + 3N + 1) + 4
transitions, independently of the contents below the delimiters.

The composed `singleProduct_run` requires one delimited table,
the label count and prime output on stack zero. It preserves the
vertex indices and reversed original-edge prefix during copying,
then consumes them in the product computation. Assembling this
input from the earlier stages remains to be proved.

### Preparing the product table from raw input

A general transformation (`shield_run`) stores each bit of stack one
as a true marker followed by its value. A false-true delimiter separates
the simulated stack from an arbitrary saved suffix. Distinct paths for
empty and nonempty reads implement each atomic transition in at most
seven steps. Evaluating loop guards through the same interface bounds
the entire simulation by nine times the original transition count.
For programs starting and ending with empty auxiliary stacks the
wrapper adds three steps for attaching and removing the delimiter.

The live branch copies the label count and degree table, runs prime
generation with the saved copy protected, then moves the count and
delimited degree rows above the prime output. Thus `tableStage_run`
constructs the required first stack directly from the raw input,
including the original rejection branch for missing items. Both
auxiliary stacks end empty. Vertex enumeration and preparation of
the other two stacks for repeated product calls remain open.

### Enumerating the expanded vertices

For a row of positive degree d, emit d clones in increasing slot
order, then the two private vertices at each of the d−1 bridge slots.
A leading record marker precedes the private flag, side bit, unary row
and unary slot. Private partners share an incidence vector but the side
bit distinguishes their keys. The order contains every vertex exactly
once (`vertexOrder_mem`, `vertexOrder_nd`), and `vertexKey_inj` proves
that distinct vertices have distinct field tuples.

The machine counts the rows of a temporary copy of the degree table.
It visits rows and slots in decreasing order while prepending records,
so the final order is increasing. Each indexed degree lookup restores
the table. Under the positive-degree hypothesis, `rawVertices_run`
starts with the raw instance and returns the product table and vertex
tape on separate stacks within tableCost + enumCost transitions.
Consuming those records and constructing their weights remain open.

### Reading a vertex record and computing its product

The program branches on the private flag, consumes the side bit and
copies the row and slot for the degree scan. For a clone it also
retains a slot counter for selection. After comparisons, the query
deck is discarded to expose the product table. The selector stops
at its first set output and fills the remaining positions with zeros,
so it cannot mistake the underlying table for more counter marks.
A private vertex skips selection and emits only zeros for original
edges. Both paths feed the same degree-based bridge construction.

Given the query deck above the product table and one vertex record
above an arbitrary list of bits, `consumeVertex_run` returns the
incident prime product above the prime output, preserves that list
exactly and empties the scratch stack. The side bit distinguishes
keys but does not affect the product of the two private partners.
Preparing the deck above the table and restoring the input layout
for subsequent records remain separate obligations.

### Batch products from the raw instance

The machine first enumerates the vertices while retaining a protected
copy of the input. It then regenerates the query deck, moves it out of
the way during table construction, and restores it above the product
table. This gives the first two stacks required by the vertex reader.

For each record, the program creates a framed working copy of the
first stack. Permuting the protected-stack transformation lets it
discard the spent copy without touching the original. A second
application protects previously accumulated products on stack two.
Each output record consists of a framed unary product followed by
the two-bit delimiter false, true. Prepending records reverses their
order. Equal products for different vertices retain separate records.

Under the positive-degree hypothesis, `rawProducts_run` proves that
the program starts from the raw instance with both auxiliary stacks
empty, consumes every vertex record and leaves the work table intact.
The transition bound is `rawProductCost`. A bound solely in the raw
input length, the greedy weight selection and the final scheduling
instance encoding still require proofs.

### Polynomial-time output of the incident products

Let L be the unary input length. On positive-degree instances,
`tableEnvelope` bounds the work table, the number of vertices and
the prime limit by B = (L + 2)^32. It uses the candidate bound,
the exact unary field sizes and the bound on each selected prime.
Substitution into the full transition count, including table
restoration for each vertex, gives rawProductCost ≤ (B + 2)^50
≤ (L + 2)^1650.

The output routine erases the working table and reads the framed
records from the third stack. It prepends one ordinary unary field
per record. This second reversal restores vertex order, preserving
both entries of every private pair. The compiled machine theorem
`productMachine_computed` proves the repository's computes predicate
with exponent 1651 for the entire input-to-product-list computation.
This loose exponent certifies polynomial time only. It gives neither
a practical runtime estimate nor a clock for the remaining weight
selection and scheduling-instance construction.

### Deterministic weights from the prime and product lists

Process the vertex products from right to left, prepending each new
weight to the output. For a product F and s prime labels, scan the
integers k from 0 through 12s + 2 in increasing order. Accept Fk if
it is 1 modulo 3 and passes the following checks for every prime p
outside F (that is, p does not divide F).

* The new weight must be nonzero modulo p.
* For every label j dividing F, the new weight plus the sum of
  previously assigned weights divisible by j must be nonzero modulo p.

There are at most 4s forbidden residues to check along the progression
k = c + 3t with c in {1, 2} chosen to give the required residue modulo
3. Each check excludes at most one of the 4s + 1 progression terms.
Thus the bounded first-match search succeeds. This version checks
every affected sum, including unfinished edges, without a table of
last vertices. The induction in `deterministicWeights` shows that
filtering previous weights by divisibility recovers the exact partial
edge mass, with repeated equal weights counted separately.

For positive degrees, `deterministicList_spec` identifies the products
with those generated by the machine and proves all Labelling conditions
and the weight bound for the resulting list. This is an executable Lean
list algorithm given the two numeric lists. Compiling its search into
the specified three-stack model and encoding the scheduling instance
are still outstanding.

### Checking a partial edge sum on the three-stack machine

The selector needs the sum of earlier weights divisible by a label j.
The machine reads the list by index, restores the scanned fields after
each lookup and contributes x unary marks exactly when j divides x.
This counts repeated entries separately. For n previous weights with
unary encoding length L, `priorScan_run` takes at most
n(14n + 10j + 26L + 58) + 3 transitions. The empty list is included.

For a candidate x and positive test modulus p, `checkMass_run` adds
the partial sum to x and returns the bit indicating nondivisibility
by p. It consumes the length, candidate and modulus but leaves the
label, previous weights and both continuations intact. This handles
one pair of labels. Iterating over the label lists and selecting the
first successful candidate remain separate machine obligations.

### Iterating over the incident labels

For a fixed test modulus p, candidate x and incident product F, the
machine scans the complete label list. For each j it produces the
disjunction of two bits: j does not divide F, or p does not divide
x plus the previously assigned mass at j. Thus nonincident labels
cannot veto a candidate. The loop combines all results with an input
Boolean, returning that Boolean unchanged on an empty list.

The label reader skips a variable-length list of earlier weights
by adding its field count to the requested index. The generic
`everyLabel_run` restores the input after each test and accounts for
the copy and restoration steps. Its specialization `edgeChecks_run`
proves the inner conjunction for arbitrary positive labels and p.
The outer modulus scan and bounded candidate search remain open.

### Testing a candidate weight

The outer scan is now verified. For each positive label p dividing F,
the machine skips the exclusion checks. Otherwise it rejects x if p
divides x or any x + prior(ws,j) for a label j dividing F. The initial
flag tests whether 3 divides x + 2. Thus the final conjunction implements
exactly allowed(ds,ws,F,x). The theorem weightTest_run bounds the step
count by testBudget and restores the input, leaving one Boolean on the
second stack. This verifies one candidate. The bounded search and final
instance encoder still need machine proofs.

### Compiling bounded search

For s labels let n = 12s + 3. The machine scans n−1 through 0.
Immediately before testing i, the incumbent is the least passing index
strictly above i, or zero if that suffix has no passing index. Acceptance
overwrites the incumbent with i. Rejection retains it. In particular,
the zero default needs no special branch even when the test accepts zero.

The more general invariant in selectFirst_run allows any initial
incumbent j ≤ n. After scanning m−1 through 0, the result is the first
match in the ascending range of length m, defaulting to j. For a test
cost bounded by C and m = n, the loop costs at most n(C + 7n + 14) + 2
steps including removal of the counter delimiter.

makePair_run builds (F, Fi) from (i, F). The replay wrapper restores
the counter and the input table after weightTest. Finally chooseWeight_run
multiplies the selected index by F and proves equality with pickWeight
for arbitrary positive labels and any prior weight list. The explicit
bound chooseCost includes the copies and restoration. This subroutine
expects n on the input stack. Iterating it over the product stream and
assembling the final instance remain separate obligations.

### Batch generation

For an input list of products fs, the third stack holds the framed
products in reverse order. The first stack stores the label count,
weight count, weights, labels and a preserved suffix. At each iteration
setRange computes the search length from the label count. After the
search, insertWeight increments the weight count and prepends the new
weight while keeping both lists in their required order. The protected
third stack retains the unread frames.

The invariant in weightLoop_run is a left fold over the remaining
frames from an arbitrary initial weight list. Starting empty on the
reversed stream gives exactly runWeights ds fs by induction, including
the empty stream (batchWeights_run). The recursive streamCost charges
each iteration for decoding, isolation and selection. Connecting the
initial table to rawProducts, bounding total cost in input size and
encoding the final rows remain to be proved.

### Polynomial time from raw data to weights

On the positive-degree branch, weightMachine now starts on dataWord
with empty auxiliary stacks. After rawProducts it removes the query
deck and positive degree records, inserts a zero weight count and
processes the saved product stream. The output is the label count,
weight count, deterministic weights, prime list and liveOutput suffix.

For input length L put B = (L + 2)^32. Each factor is at most B³ and
each selected weight is at most B³(12B + 3). The table starts with at
most 2B + 2 bits. Each insertion adds two bits plus the value of the
new weight. Reserving this maximum growth for every unprocessed frame
gives the invariant in streamLimit. The additional work after rawProducts
is bounded by (B + 2)^65. Combining both stages gives a conservative
(L + 2)^2146 step bound in weightMachine_computed. This exponent
certifies polynomial time only. The theorem ends at the weighted table,
before construction and serialization of the scheduling instance.

### From the weight list to the sorted batch

Let T be the sum of the weights. The reserve for 3 is T/3. Every
other label p exceeds 3 and its incident mass is at most T, so its
reserve cannot exceed T/3. Divisibility of T by 3 then gives the exact
width W = T + 1 (width_total). No maximum search over reserves is needed.

The list rawRows concatenates the vertex weights, the incident masses
computed by divisibility tests, and W minus the reserve copies of each
label including 3. The proof rowsPerm counts each value across all three
sources, so equal lengths from different sources retain their full
multiplicities. Descending sorting now recovers the batch pointwise.
For positive degrees, sortedReduction proves that the resulting instance
is feasible exactly when the original triples admit a packing. This
identifies the required output of the row constructor. Its three-stack
implementation and the final parameter serialization remain open.

### Three-stack sorting

The sorter reads framed unary lengths from the third stack. To insert
x, it moves exactly the initial run of values strictly greater than x
to the second stack, then restores them above x. The trailing zero
sentinel always stops this comparison, even for x = 0. Restoration
uses the emptiness of the second stack, so zero-valued fields can
also be restored. Equal lengths retain their multiplicities.

The invariant in sortLoop_run records a permutation of the reversed
unread stream followed by the current sorted list. The final list is
nonincreasing, which determines it uniquely up to equality. In
sortRows_run the reference output is descending merge sort. For n
rows of length at most B the step bound is n times sortStep(n,B)
plus one, polynomial in n and B. The sorter preserves the suffix
after the sentinel. Generating the framed rows from the weight table
and encoding the remaining instance fields are still separate steps.

### Assembling the row stream given the anchors

For every positive label p the machine retrieves p by index and sums
the weights divisible by p. Replaying this operation restores the table
between labels. A second scan prepends the vertex weights, leaving the
anchor suffix untouched. The resulting sequence is exactly rawRows
when the suffix contains anchorValues in unary.

packRows converts that sequence to frames on the third stack in
reverse order. The sort invariant cancels this reversal, so sortFields
returns the same descending order even with repeated lengths.
assembleRows_run combines these operations and preserves the original
weight table after the row sentinel. Its second input stack must still
be initialized by a separate anchor generator.

### Removing the anchor input

For positive d and n divisible by d, chargeQuota consumes d unary
marks per iteration and removes one mark from a width counter W.
The invariant after q blocks is a remaining counter of W minus q.
The divisor is restored from the third stack at every iteration.
issueCopies_run emits exactly W minus n/d copies of d when n/d ≤ W.

For ordinary labels the selected summands are all divisible by the
label, and their sum is bounded by the total. For 3 the machine uses
the full sum, whose divisibility follows from the labelling theorem.
anchorsCode_run computes both kinds of multiplicity, preserving the
weight table. buildRows_run now needs empty auxiliary stacks.

On positive-degree inputs rowsMachine_run starts at dataWord and
produces every row of a batch in descending order, followed by the
sentinel and preserved weight table. The associated scheduling instance
is feasible exactly for packable inputs. The explicit cost still needs
a global polynomial bound in input length. The output also needs the
instance header, rational parameters and removal of the working suffix.

### Row clock and parameter serialization

For a weight table of length N, at most 2N non-anchor rows and
(N + 1)² anchor rows are created. Each value is at most N + 3.
Substitution into the scan and insertion costs bounds buildCost by
(N + 2)^26. With L the raw data length, rowsMachine_computed gives
the conservative (L + 2)^7723 clock for the full positive-degree row
construction, including the weight generator.

Let K be the first sorted length, m the number of prime labels and
S their sum excluding 3. Set A = K + 2 and V = (m + 2)A. The deadline
simplifies to V(S + 4) − 1. All five parameters are integers, so their
rational encoding consists of the ten fields
[A, 1, V, 1, 1, 1, 1, 1, V(S + 4) − 1, 1]. Theorem parameterWire
checks this identity against the original encoder for distinct labels
excluding 3. The three-stack routine parameterCode_run consumes K, m, S
and prepends these fields to the second stack. Extracting those inputs,
emitting the header and composing the final clock remain to be done.

### Completed unary reduction

The live branch drops the preprocessing scratch data, constructs the
weighted table and sorts the rows. The encoder saves the first length
K, skips the rows and the counted weight list, then sums the prime
labels. It restores the row tape and emits the parameter suffix.
A second pass counts the rows, copies their lengths and prefixes the
width and count. Finally it clears the work tape and reverses the
output twice to place the exact unary word on stack zero.

The final encoding step costs at most (T + 2)^26 for row tape length T,
including its preserved suffix. The live branch uses at most (L + 2)^46334
steps for raw input length L. The exponent is deliberately loose.
Theorem strongMachine combines this with the zero-degree rejection
branch and establishes StrongHard for all input triples. This proves
the first disjunction of OpenProblem. A complete solution still requires
the binary Gap reduction in the stated machine model.

### Binary gap semantics

The formal binary construction uses a shift by three bits in place
of the earlier factor six in the exploratory note. For positive inputs
summing to 2A, set W = 8A + 2. Use lengths 8aᵢ together with 2 and
8A + 4. Their total is 3W. The larger extra length exceeds W, and a
subset totaling W must include 2 by reduction modulo eight. The
capacity certificate BinaryWave.partitionIff is transported through
the sorting permutation by budgetBridge. Thus the integer base cost
(launch count plus twice the layer sum) is at most eight for some plan
exactly when a partition exists.

Write D = 2^(bitlength(A) + 5). For any fixed rational ratio ρ below
9/8, choose a natural k with ρ(8·2^k + 1) < 9·2^k. Set C = D·2^k,
launch cost C, streaming cost 2C, both reduction parameters one, and
deadline 8C + D. The extra charge is at most one plus total volume,
hence at most D. A yes instance meets the deadline. In a no instance
the integer base cost is at least nine, so every plan costs at least
9C, strictly above ρ times the deadline.

Theorem gapWire verifies these inequalities for the actual sorted
batch and its exact binary serialization. Theorem gapOfCompiler is
conditional on constructing a polynomial-time machine for gapWord.
That binary compiler remains outstanding.

### Binary framing and comparison

frameBatch_run converts the positive A field and item fields into
framed rows in reverse order. Each data bit has a true marker and
each field ends in false. With least significant bits first, inserting
three low bits constructs 8x, 8x + 2 or 8x + 4 without enumerating x.
The batch pass takes at most seven times the input suffix length plus
two transitions. The leading field for the item count is separate.

digitLess_spec uses a single flag for the order of the already-read
low bits. A differing higher bit replaces that flag. If only one
canonical expansion has bits left, that number is larger. The
three-stack program checkDigitOrder_run returns the strict comparison
and restores both operands and the suffix. Its cost bound is linear
in the framed input tape length. These routines still need to be
composed with binary sorting and serialization.

### Binary sorting and row serialization

The insertion procedure compares adjacent framed binary lengths and
moves strictly larger rows to a temporary stack. Restoration places
the new length before the first equal or smaller value. The invariant
in digitSort_run tracks the combined bit length across the unread and
sorted lists. Each insertion preserves that length because it is a
permutation, including when values coincide.

All constructed lengths are positive. Their nonempty bit strings let
reverseDigits distinguish a row from the final false sentinel. The
serializer uses a replayed scan for the data bits and a second scan
for their length prefix. Reversing the row order before prepending
these fields restores the exact descending binary sequence.

For N the length of the encoded target A followed by the item fields,
the framed list and sentinel occupy at most 7N + 10 bits. Theorems
sortedGap_run and sortedGap_bound verify the three-stack program from
that input suffix to all sorted binary row fields in at most (N + 2)^28
transitions. This bound excludes the batch header and cost parameters.
