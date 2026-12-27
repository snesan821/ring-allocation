# The square-root gap for greedy allocation on a cycle

Sri Nesan · 27 December 2026

Each arriving job picks two neighbours on a ring and goes to the one with less work. How far apart are the busiest and idlest servers? **Their expected load gap is at most a constant times the square root of the number of servers.** This holds at any fixed time from equal loads and in equilibrium.

[Read the paper](paper.pdf) · [One-page argument](paper.pdf#page=2) · [TeX source](paper.tex) · [Lean result](lean/Exact.lean) · [Statement map and audit](AUDIT.md)

## The question and answer

[Obinna Okechukwu, 5 October 2026, Problem 9.1, p. 26](https://arxiv.org/pdf/2609.38726v2#page=26) asks for the expected gap from equal loads at all deterministic times and under every invariant law. The two answers are yes. Theorem 1 gives the stronger second-moment estimate

$$
\max\left\lbrace\sup_{k\ge0}\mathbb E_0[G(X^{[k]})^2],
\sup_{t\ge0}\mathbb E_0[G(X_t)^2],
\mathbb E_\pi[G^2]\right\rbrace\le Cn .
$$

Here $n\ge3$, $C$ is absolute and $G$ is the maximum load minus the minimum. Each round independently selects a uniform edge and adds one to its less loaded endpoint, using a fair coin on ties. The first term concerns exactly $k$ jobs. In the second, each edge has an independent Poisson clock of rate one. The last term uses the unique invariant probability after identifying profiles that differ by a common shift.

Each expected gap is at most $\sqrt{Cn}$. Okechukwu's [Theorems 1.1 and 1.2](https://arxiv.org/pdf/2609.38726v2#page=2) give the matching order in equilibrium and at $t\ge n^2$ or $k\ge n^3$. The earlier equilibrium upper bound was $2n$ by [Olesker-Taylor, Sauerwald and Zanetti, 13 July 2026, Corollary 1.9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol381-aofa2026/LIPIcs.AofA.2026.26/LIPIcs.AofA.2026.26.pdf#page=6). The order $\sqrt n$ was conjectured before, see [Bansal and Feldheim, 20 November 2021, p. 2](https://arxiv.org/pdf/2106.06051v2#page=3). The supremum in the problem is over expectations. The proof gives no useful constant, no uniform exponential tail at this scale and no estimate for the maximum ever reached in a run.

## Why the proof works

A mark records the edge and tie bit. If an extra job is added to one copy, two copies driven by common marks continue to differ by one unit. The motion of this unit can be described by averages over consecutive marks that would send a job to the same server.

Large neighbouring load differences can delay these averages. Sections 2–6 first bound the delay crudely, then use two constrained least-squares fits to show that a very large drop in one block usually affects the next block too. Doubling the block length gives a uniform moment of order strictly above two for an individual load difference. The gain makes the waiting costs summable and lets Sections 7–8 compare averages on successively shorter intervals.

## What happens if rates change?

[Section 9](paper.pdf#page=15) gives a separate hand proof for a connected graph whose positive edge rates sum to $n$. If one vertex set has slack $\varepsilon$ and every other nontrivial set has slack at least $c\ge2\varepsilon$, with $c\le1$, equation (24) compares the scaled equilibrium gap $\varepsilon G$ to an exponential variable of mean $1/2$. Slack is the size of the set minus the sum of edge rates internal to it.

This gives even rings where every rate differs from one by less than $2/n$, equilibrium exists, and the mean gap is asymptotic to $n^8/2$. The power eight is a choice of $\varepsilon=n^{-8}$. Smaller slack gives larger gaps, so no function of $n$ alone bounds them. The uniform estimate needs a condition on rates. Section 9 is outside the Lean proof.

## Reproduce the checks

**Read the statements first.** [Statement.lean](lean/Statement.lean) defines the rule. [StatementA.lean](lean/StatementA.lean) defines Poisson weights and invariance. [Problem.lean](lean/tests/Problem.lean) imports only `Exact` and spells out all six moment bounds. Physical time in Lean starts with the Poisson mixture. [Page 17](paper.pdf#page=17) gives the derivation from independent clocks. The lower bounds are cited results.

**Run the small cases.** From this folder run `python3 -B verify.py`. It uses only the Python 3.9 standard library. Run `python3 -B check_sharp.py` for the additional exact checks. Both finished together in under 20 seconds under Python 3.9 here.

**Rebuild everything with one command.** On Linux use Bash, Git, `flock`, a C99 compiler (`cc`), Python 3.9 or newer, Tectonic with its TeX resources, and the [pinned Lean toolchain](lean/lean-toolchain) including `leanchecker`. The proof reads the precompiled packages at the [manifest revisions](lean/lake-manifest.json). From this directory run

```sh
./rebuild.sh
```

The default package directory is `lean/.lake/packages`. Set `LEAN_PACKAGES` for a shared cache and `TECTONIC` for a compiler outside `PATH`. The [setup notes](AUDIT.md#reproduction) explain how to prepare a new machine. The script checks the generated figure data against the committed files, reruns the numerical tests, rebuilds the PDF, compiles and replays the 180 proof modules serially and tests their public statements. It never builds Mathlib.

The clean build took 23 min 6.98 s with peak resident memory of 2,607,244 KiB. The [replay record](REPLAY.txt) lists the declaration counts and 36 selected axiom sets. All 2,509 local declarations passed the transitive axiom check.

## A measurement

After exactly $n^3$ jobs from equal loads, 96 independent runs at $n=256$ gave a mean of $1.731$ for $G/\sqrt n$, with a half-width of $0.084$ at two standard errors. [Figure 2](paper.pdf#page=18) shows all 15 sizes, with exact enumeration for $n=3,4,5$. The experiment measures a fixed round count. It does not estimate the best constant in the theorem.

| File | Contents |
|---|---|
| [QUESTIONS.md](QUESTIONS.md) | Questions, decisions and limits |
| [PROOFS.md](PROOFS.md) | Detailed derivations, objections and small cases |
| [AUDIT.md](AUDIT.md) | Every numbered result, corresponding Lean declarations, verification and sources |
| [simulate.c](simulate.c) · [measurements.csv](measurements.csv) | Fixed-seed sampler and integer sums |
| [measure.py](measure.py) · [measurements.tex](measurements.tex) | Exact enumeration, error bars and plot inputs |
| [verify.py](verify.py) · [check_sharp.py](check_sharp.py) | Finite checks of proof steps |

## Who did what

OpenAI’s GPT-6.3 Astra found and wrote the proofs. The hand proof of the $\sqrt n$ bound was read line by line by Anthropic’s Claude Opus 5.6. A later run of the same model read this manuscript, compared the Lean statements with the printed problem, and rechecked Section 9 and the clock derivation by hand and on small cases. It did not review the Lean proofs. Sri Nesan ran the project and takes responsibility. No mathematician has refereed it.

An AI assistant searched the public web, arXiv and the 2026 proceedings on 27 December 2026 and found no earlier answer to Problem 9.1. No person has confirmed priority. The code is under MIT and the text under CC BY 4.0. See [LICENSE](LICENSE).
