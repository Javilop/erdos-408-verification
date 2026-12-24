# Erdős #408 · Lean verification of the two density questions

**Yes to both questions in the normal-order sense.** Write $f(n)$ for the least positive number of iterations of Euler's totient needed to reach $1$. The ratio $f(n)/\log n$ has a limiting distribution and converges to a constant on a set of natural density one. The constant lies in $[1/\log 3,1/\log 2]$.

The proof is due to **Plasma AI**. [Its manuscript](https://github.com/plasma-ai/erdos-408/blob/8ff35f2226e581306b082f30f383afe92e04b4a2/paper/totient_iterates.pdf) gives the analytic argument. [Palomar's October registration](https://data.palomar-registry.org/entries/PALOMAR-2026-10-19-000009-v1.json) credits **Jacob Parish**. This repository replays that formalization, checks it against the [Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/408.lean) and examines the wording in [Thomas Bloom's catalogue](https://www.erdosproblems.com/408) and [Erdős Problem a Day](https://erdosproblemaday.com/problem/408).

The qualification about normal order matters. **Every exact level set has density zero.** For any fixed real $a$, at most $\lfloor\log N/\log 2\rfloor+2$ positive integers $n\le N$ have $f(n)/\log n=a$. On the other hand, for one constant $\alpha$ and every $\epsilon>0$, the proportion with $|f(n)/\log n-\alpha|<\epsilon$ tends to one.

## What the verification adds

[Bridge408.lean](Bridge408.lean) and the [final conclusions](Consequences.lean.in) check the following points.

* **Height.** The upstream Lean definition and the Formal Conjectures definition agree by reduction. The manuscript also permits zero iterations, so its height at 1 is 0 and the Lean challenge's height at 1 is 1. The heights agree everywhere else. Lean defines division by zero to give zero, so the normalized functions agree even at 1. The four original Formal Conjectures tests for 0, 1, 2 and positive powers of 2 are checked.
* **Density.** The [Formal Conjectures definition](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjecturesForMathlib/Data/Set/Density.lean) takes an optional ambient set. With its default of all naturals, the partial density agrees with the one in Plasma AI's challenge. Counting $0\le n<N$ or $1\le n\le N$ changes the numerator by at most one. A squeeze argument proves the two limits equivalent for every set and every proposed density.
* **Distribution and concentration.** Both conclusions hold under either counting convention. The first retains the continuity-point condition on the distribution function. The second requires every strictly positive tolerance.
* **One fixed set.** From Plasma AI's exceptional-count bound, the verifier proves that the set satisfying $|f(n)-\alpha\log n|\le \log n/\log\log n$ has density one. Along that single set the ratio converges to $\alpha$. The restricted filter is proved nontrivial. This checks the manuscript's conclusion directly from the quantitative theorem.
* **Pillai and exact equality.** The adapter derives the two [Pillai bounds](https://doi.org/10.1090/S0002-9904-1929-04800-6) from Plasma AI's [additive companion](https://github.com/plasma-ai/erdos-408/blob/8ff35f2226e581306b082f30f383afe92e04b4a2/Erdos408/Additive.lean). On each exact level, $f$ is injective for $n\ge2$ because $f(n)>0$ and $\log$ is injective there. The upper bound on the possible heights gives the logarithmic count above. A separate [Palomar registration by Skyler Niedzielski](https://data.palomar-registry.org/entries/PALOMAR-2026-12-04-000050-v1.json) already covers the Pillai variant.

The catalogue's third, open-ended question concerns the largest prime factor of a growing totient iterate. A [separate written deduction](Iterates.md) from Ford, Konyagin and Luca’s Theorem 5 gives the familiar subpower bound on a single density-one set, uniformly in all later iterates. This deduction uses the published theorem by citation and is outside the Lean run. The value of $\alpha$ is not computed.

## Reproduce

Use Git, curl, Python 3.10 or later, network access and the [Lean 4.35.0-rc3 release](https://github.com/leanprover/lean4/releases/tag/v4.35.0-rc3), including Lake and leanchecker. With elan, from this repository's root, run

```sh
elan toolchain install leanprover/lean4:v4.35.0-rc3
python3 -u verify.py
```

The [GitHub Actions workflow](.github/workflows/verify.yml) runs the full command with the official Linux archive checked by SHA-256. A full build covers several thousand source files. For smaller checks use

```sh
python3 -u verify.py --sources
python3 -u verify.py --interface
```

The first command authenticates sources and compares declarations without invoking Lean. The second builds the upstream statement and additive modules and checks the adapter with the three analytic statements as explicit parameters. It checks Pillai and the exact level-set result unconditionally, audits 31 declarations and replays the three verification modules against their imports. Only the default invocation builds the full analytic solution and replays all imports from an empty environment.

## Checks in the full run

1. [verify.py](verify.py) fetches [the registered commit](https://github.com/plasma-ai/erdos-408/tree/4ea44bf911f8668aec10ec25c4b309e8ed476666) and [the December revision](https://github.com/plasma-ai/erdos-408/tree/8ff35f2226e581306b082f30f383afe92e04b4a2). Only README.md and formalization.yaml differ. The verifier checks the registration, the registered Challenge and Solution digests, the license, and a SHA-256 manifest covering all 3,938 Lean files and 14 configuration, license and provenance files. It separately checks the import closure.
2. [targets.py](targets.py) compares both [the snapshot used by Plasma AI](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/408.lean) and the later Formal Conjectures snapshot linked above. It extracts the two density definitions, the height, the four tests and three theorem headers. Each target keeps its binders in a separate namespace. It also checks the headers of all three upstream theorems against Challenge. Neither the upstream nor the Formal Conjectures statement stubs are imported.
3. The nine locked dependencies include [Mathlib at c55e6e78](https://github.com/leanprover-community/mathlib4/tree/c55e6e786f49471c72fbddbec5415808896aec1e). Lake fetches the cache for 416 direct Mathlib imports and runs `lake build +Solution`, whose source closure contains 3,727 modules. The verifier checks that the tracked code and dependency revisions stayed unchanged.
4. Lean checks the generated targets, bridge and final bindings with implicit binders disabled and warnings treated as errors. All 34 transitive axiom reports must be present in order and may use only `propext`, `Classical.choice` and `Quot.sound`. The three source theorems and all six final conclusions must report that exact set.
5. The verifier checks that changing bytes invalidates each registered source digest. Lean must reject [four altered statements](Controls.lean.in) involving arbitrary thresholds, zero tolerance, relative density and exact equality. An isolated placeholder must trigger the axiom audit. Finally `leanchecker --fresh -v Verify408` replays the full environment.

## Attribution and source history

[Plasma AI's metadata](https://github.com/plasma-ai/erdos-408/blob/8ff35f2226e581306b082f30f383afe92e04b4a2/formalization.yaml) identifies the team as author and maintainer and credits Claude Opus 5.5 in Claude Code for the Lean work. [Jacob Parish committed the initial formalization](https://github.com/plasma-ai/erdos-408/commit/9f5ca9846cf748337786b6cdd5a8e1d617af0539). [Andrew Turner moved it to the registered toolchain](https://github.com/plasma-ai/erdos-408/commit/6bf8a12d44dd6a5f162d1e3d6f300a345a77dde4). The [earlier Palomar run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/39195414479) and [claim summary](https://erdosproblems.ai/wiki/problems/arithmetic_functions/E0408/claims/2026_10_14_plasma_ai) document prior verification and scope. This is a mechanical check of formal statements and proofs. It supplies no independent human peer review.

The method builds on Erdős, Granville, Pomerance and Spiro's conditional work. Plasma AI derives the needed extensions of OpenAI's prime-predecessor estimates and uses OpenAI's zero-free half-plane and weighted dilation graph results. The [vendored libraries and provenance](https://github.com/plasma-ai/erdos-408/tree/8ff35f2226e581306b082f30f383afe92e04b4a2/vendor) credit OpenAI's internal model, Yao Xu and the agents used for totient-fibers-lean4, Alex Kontorovich, Terence Tao and the PrimeNumberTheoremAnd contributors, and Adam Benenson for rellich-kondrachov.

Upstream proof files, their vendored dependencies and the Formal Conjectures sources are fetched into a disposable workspace. Their respective Apache-2.0 licenses and notices apply. The adapter was prepared with OpenAI Codex.

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
