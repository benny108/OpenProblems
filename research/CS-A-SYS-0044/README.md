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
