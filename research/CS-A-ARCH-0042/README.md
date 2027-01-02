# Bounded switching in a finite receiver game

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted with derivation, implementation and verification.

Partial result for [CS-A-ARCH-0042](https://github.com/BoundlessResearch/OpenProblems/tree/main/problems/CS-A-ARCH-0042).
[Ariadne §§IV–V](https://arxiv.org/html/2612.48541v1) motivates the model.
A concrete game must encode receiver-visible state, FIFO contents, pending operations,
and admissible local decisions. For each fixed tag assignment and FIFO budget,
each action gives a nonempty set of possible one-cycle outcomes. A true flag
marks completion of the monitored switch. To monitor a whole round, include
the round tracker in the state. Incorrect matches must lead to a losing sink,
never silently disappear from a nondeterministic action. A legal terminal
state may repeat a flagged self-loop. Unbounded environmental stalls defeat
any finite deadline. Full state observation is assumed.

Switch.lean proves equivalence between an invariant with a countdown and a
stationary ranking certificate. Take each state's smallest safe countdown.
Every noncompletion must strictly decrease it. Conversely every countdown
between that rank and H is safe. This removes a timer from the scheduler.

In switch.py, synthesize starts from all states. Within a candidate region,
layer k adds states with a live action whose completions stay inside and
whose other outcomes lie in earlier layers. Discard unranked states and
repeat. No valid certificate is lost by induction on its rank in each pass.
At stabilization, the layers and chosen actions give the converse certificate.
There are at most n nonempty layers for n states. Hence any finite attainable
bound can be reduced to n, and optimum uses monotonicity to search [1,n].
Run python3 switch.py to compare all 65,536 two-state, two-action games at
deadlines 1 through 3 with explicit countdown safety iteration.

This establishes the switching subproblem for supplied transitions. Deriving
the transition system and tag/FIFO bounds for arbitrary mappings remains open.

## Joint synthesis with a static receiver code

Receiver.lean proves a fixed-plan characterization. Join two active message
identities if the same visible context can demand different operations for
them. A tag code must properly color this graph, including rejecting self
conflicts. Conversely a color and context determine a unique required
operation whenever used. Include the source port in the context only if the
decoder observes it independently. For each initially empty queue, record
every prefix's cumulative admissions a and removals r, including transient
peaks in the specified within-cycle order. Exact capacity feasibility is
r ≤ a ≤ r+B throughout. This assumes legal, ordered operations and no hidden
storage. For any n, n different actions under one common context need n tags,
and n forced admissions before the first removal need depth n. Both bounds
are attained for those demands. They do not bound a remapped application
that can serialize or redirect traffic.

Run python3 joint.py. For a finite fully observed model, solve enumerates
stationary policies, discards unreachable decoding demands, constructs a
decoder by backtracking and minimizes worst completion gaps. Inputs must
encode every alternative outcome, its decoding requirements and maximum
occupancy in the supplied action summaries. A failed action is unavailable.
Fixing a static code and capacity first leaves a switching game. By exactRank
a winning countdown invariant yields stationary decisions, so enumeration
loses no feasible deadline. Choosing one common code over reachable actions
is essential. Separately optimizing each state's decoder can be unsound.
The search is exponential. The toy example achieves two ticks at one tag
and one slot, one tick with either resource doubled. The action summaries
are illustrative inputs, not measurements. Lean covers the two equivalences,
not Python execution or generation of the game from hardware.

## From mapped FIFO instructions to a game

Run python3 fifo.py. A control location may encode pending pipeline operations,
tile state and a round monitor. Each issue rule checks FIFO heads, removes
the requested words, then dispatches a finite list of multicast messages.
All destinations must have space on every possible branch. A rejected
issue has no effect. Only the chosen action costs a cycle. State exploration
terminates for finite control, finite alphabet and bounded queues. The
scheduler sees the state, but dispatch decoding sees only the declared
context and tag. Identity in the FIFO denotes the semantic payload after
routing. Head predicates must be observable in the modeled hardware.

Three families isolate the resource assumptions.

* A producer writes n words before yielding to a drain of n single reads.
  Depth below n blocks the producer before the drain is enabled. At n the
  unique repeating schedule completes in 2n ticks. No spill or bypass.
* A dispatch has n possible outcomes on a common context with distinct
  target queues. The decoder requires n distinct labels. At n labels each
  outcome can be consumed on the next tick with unit depth.
* For n distinct destinations, suppose the decoder observes a send slot
  and tag, with enough parallel lanes, no observable lane index, one word
  per destination and a final simultaneous join. Slots.lean proves that
  h send slots with t tags suffice exactly when n ≤ h*t. For positive t
  send identity i at slot floor(i/t) with tag i mod t, then join after
  ceil(n/t) slots. Unit depth suffices. The final join adds one tick.
  This is a tight family under stated bandwidth and observation assumptions,
  not a universal latency formula for other mappings.

The executable checks the first two families for n=1 through 8 and resource
budgets 0 through 9, the parallel and serialized two-word schedules, a
head mismatch and an overflowing multicast branch. It models abstract
instructions rather than the full Ariadne implementation.

## Joint theorem

Full.lean is self-contained apart from Mathlib. The joint theorem fixes a
single tag assignment and decoder before quantifying over issue outcomes.
From a safe implementation, collect the enabled actions. Its decoder
colors their combined conflict graph and every queue prefix fits. Conversely,
a certificate supplies a common decoder and legal occupancy witnesses.
The ranked decisions remain available after decoding because each selected
action has a successor, and enabling that action preserves all its outcomes.
The timer equivalence then recovers countdown safety. The other conjuncts
give the mandatory burst and slot bounds. The theorem assumes complete
operational input relations. It does not certify a particular RTL design.

Run python3 check_joint.py for 16,384 comparisons over 4,096 two-state
models and four resource pairs. The reference enumerates complete static
codes and decoder tables before solving the explicit countdown game.
This reverses the policy-first search in joint.py. It covers one context,
two identities, two destinations, and positive tag and depth budgets 1 or 2.
The comparison includes infeasible instances.
