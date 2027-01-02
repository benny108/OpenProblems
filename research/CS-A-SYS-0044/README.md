# An interruption-safe order for a given monotone update

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.

Partial work on [CS-A-SYS-0044](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-SYS-0044)
motivated by [Ahmed](https://arxiv.org/abs/2612.48998). This addresses
question 3. The two weight images must already be bitwise compatible.
Number only the n bits changing from one to zero. Freeze the auxiliary
parameters. Assume atomic bit steps and a finite loss oracle for each
intermediate image. Interruptions include the start and end of the update.

A state S lists pending bits. Clearing i leads to S minus i. At the empty
state the optimum equals the terminal loss. At every other state take the
maximum of the current loss and the least child optimum. Crash.decision
proves feasibility at a specified bound iff some permutation stays within
it. Crash.optimum gives an attaining permutation. This recurrence has
2^n states and n 2^(n-1) edges for n positive.

crash.solve explores from the initial state by increasing path maximum.
When a state is first discovered, its parent has the smallest extracted
cost among predecessors. No later parent can improve the child because
the update is max(parent cost, fixed child loss). More directly, costs
are extracted in nondecreasing order. At the first extraction of the
target, every extracted state strictly below the target value has had all
children examined. A child with strictly smaller loss must have been
extracted before the target too. These states form the returned cut.
The algorithm needs at most one oracle call and one heap insertion per
state. Assuming unit mask operations and loss calls, worst-case time is
O(n 2^n) and storage O(2^n). This is intended for small updates.

crash.verify separately checks the permutation, replays all its losses,
and checks closure of the cut below the claimed value. A cheaper path
would stay inside the cut yet finish outside it. Crash.cut proves this
lower certificate independently of heap behavior. Python execution and
hardware atomicity are outside Lean. Run python3 check_crash.py for
326 comparisons with direct permutation enumeration and a case where
greedy gives peak 9 while the optimum is 1.

There is an oracle obstruction to scaling exact certification. Assign
loss one to every middle-layer mask and zero elsewhere. Every permutation
crosses this layer, so the optimum is one. Changing just one middle mask
to zero yields optimum zero by clearing its complement first. Any exact
deterministic value algorithm must query all binomial(n,floor(n/2))
middle masks on the first instance. This applies even to continuous
extensions of these vertex values by multilinear interpolation. A
structured neural loss may admit faster methods.

## Erase-free capacity

For this implementation a counts auxiliary bits. Convert a count of
auxiliary words to bits before calling menus. The low db bits encode d
words of b bits. Budget floor(rho d) counts changed primary words per
step. An update must clear at least one available bit, may touch auxiliary
bits and must pass the observed task's risk cutoff. Distinct masks matter
even at equal popcount. Any loss on the finite vertices can be extended
continuously by multilinear interpolation.

Capacity means guaranteed successful steps against arbitrary task arrivals.
For each task take the maximum of 1 plus the successor value over admissible
submasks, using zero for an empty menu. Take the minimum over tasks.
Strict progress gives a DAG. Capacity.optimal identifies this number with
the greatest winning depth. Capacity.tight attains the initial popcount
when every task allows a one-bit step everywhere. From an all-ones image
with at least one editable primary word per turn the range over risk
tables is exactly 0 through db+a. To realize depth j, accept precisely
masks with at least db+a-j ones. With cap zero primary bits are frozen
and the same construction on auxiliary bits gives 0 through a.
No single positive guarantee follows from dimension alone. Permitting
no-op updates would allow infinite capacity for constant tasks. The
reference algorithm enumerates submasks, with up to 3^(db+a) state and
successor pairs per task.

## Renewal stopping

Use bounded regenerative cycles. At each task, either program a strict
successor or serve by full erase and rewrite, returning to the specified
fresh state. A reset ends the cycle and counts as one serviced task.
The demonstration uses iid finite tasks with rational probabilities.
The state may include drift history when computing contingent plans.
Include wear and weighted excess risk in each cost. In particular a
program step can charge per bit and reset can include both erase and
rewrite. Dependence on auxiliary capacity and observed risk enters
through the menus and costs.

For trial rate g subtract g from every step. Stop at the first observed
state where reset cost minus g is no greater than the minimum over
program cost minus g plus expected transformed value at the successor.
Expectations precede the next observation. Backward induction minimizes
expected cycle cost minus g times expected duration. Renewal.existsRate
identifies a unique zero among the finite contingent plans. Starting at
zero, replace g by the minimizing plan's expected cost divided by expected
duration. After the first step each nonterminal iteration strictly
decreases the rate among finitely many ratios. Repeating an attaining
plan has that long-run rate by regeneration. For any history-dependent
selection each conditional expected transformed cycle cost is nonnegative
by Renewal.mixture. Summing cycles begun before a horizon and discarding
the bounded final overhang gives the same asymptotic lower bound in
expectation. This argument requires bounded cycle costs and lengths.
No universal scalar rule is asserted for unrestricted nonstationary drift.

Full.lean contains all three formal targets and proofs. Run python3
check_flash.py for explicit plan enumeration and independent winning-set
checks on 128 small instances and two auxiliary-budget cases.
