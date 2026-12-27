# Questions and verdicts

Sri Nesan · 27 December 2026

The first two rows are the two questions in [Okechukwu, 5 October 2026, Problem 9.1, p. 26](https://arxiv.org/pdf/2609.38726v2#page=26). The exact wording appears on [page 1](paper.pdf#page=1). Here $G$ is the load range. All verdicts refer to this work.

| Question | Verdict | Evidence or reason |
|---|---|---|
| From a flat start, is the expected greedy gap on the cycle $O(\sqrt n)$ uniformly over deterministic physical times? | Settled, yes | Theorem 1 gives a second moment at most $Cn$. [Lean](lean/Exact.lean) begins at the independent Poisson mixture. Section 10 derives the mixture from clocks. |
| Does the expected bound hold under every invariant law modulo common translations? | Settled, yes | Theorem 1 and [equilibrium](lean/Equilibrium.lean) also give existence and uniqueness on representatives. |
| Does it hold at every deterministic number of jobs? | Settled, yes | The common-mark comparison in (3) works even at a prescribed phase. [RootTransfer](lean/RootTransfer.lean) proves the transfer. |
| Does a single stationary slope have a uniform moment above two? | Settled, yes | Proposition 10 and [Fit.slopeGain](lean/SlopeMoment.lean). |
| Is a uniform bound plausible for rates very close to one on stable rings? | Settled, no in general | Section 9 gives stable rings with all rates within $2/n$ of one and mean stationary gap asymptotic to $n^8/2$. The fixed-count and physical-time uniform bounds would pass to equilibrium. Hand proof only. |
| What happens if one set approaches saturation in a finite weighted graph? | Settled under a separation condition | The estimate in (24) compares the scaled stationary gap against an exponential of mean $1/2$ for every Lipschitz test. Section 9 and [PROOFS.md](PROOFS.md) give the assumptions and proof. |
| What is the best constant for the uniform ring? | Tried | The exact cubic-horizon values are lower bounds on a uniform first-moment constant. The estimates at the doubling step are far too loose to identify it. |
| Does the gap have an exponential tail uniformly at square-root scale? | Tried | The drift gives exponential integrability for each fixed system. Its constants depend on the size. The stronger moment here is for one slope. |
| Does the proof give a sharp upper bound for regular graphs or for the square torus in Problem 9.2? | Dropped | The mark order and one-dimensional variation estimates used in Sections 3 and 7 do not supply the needed comparison on these graphs. The weighted instability example does not answer the unweighted regular case. |
| Can the observation time be chosen after seeing the path? | Dropped | The printed supremum is over expectations at fixed times. The comparison and the measurements keep that quantifier. |

The proof and attempted counterexamples are in [PROOFS.md](PROOFS.md). The [audit](AUDIT.md) records which parts have a formal proof and which source pages were checked. Priority remains unchecked.
