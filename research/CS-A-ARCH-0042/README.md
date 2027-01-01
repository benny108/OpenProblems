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
