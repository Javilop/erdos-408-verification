# The largest prime factor along a growing iterate

This written argument concerns the additional open-ended question on
[Thomas Bloom’s page](https://www.erdosproblems.com/408). It is separate
from the Lean checks for the distribution and concentration of the height.
The answer below is already noted in the comments to
[Formal Conjectures, question 408](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/408.lean).
The analytic input is due to **Kevin Ford, Sergei V. Konyagin and Florian Luca**.

Write $P(m)$ for the largest prime divisor of a positive integer, with
$P(1)=1$, and $T_j$ for $j$ iterations of Euler’s totient, starting at
$T_0(n)=n$. Fix **any** integer-valued $k(n)\to\infty$, for example
$\lfloor\log\log n\rfloor$ for sufficiently large $n$. There is a set $S$
of natural density one on which

$$
\sup_{j\ge k(n)}\frac{\log P(T_j(n))}{\log n}\longrightarrow 0.
$$

The set can depend on the chosen function. No monotonicity of that function
is needed.

## From a fixed iterate to a varying one

Each prime divisor of $\phi(m)$ is either a prime dividing $m$ or a divisor
of $p-1$ for some prime $p\mid m$, by the product formula for $\phi$.
Thus $P(T_j(n))$ is nonincreasing in $j$, including after the value 1.

Fix $a>0$ and $0<\delta<1$. Apply
[Ford, Konyagin and Luca, *Prime chains and Pratt trees*, Theorem 5, p. 5](https://ford126.web.illinois.edu/wwwpapers/chains.pdf#page=5)
with exponent $a/2$ and exceptional fraction $\delta$. There is a fixed
$h$ such that, for all sufficiently large $X$, at most $\delta X$ positive
integers $n\le X$ fail $P(T_h(n))\le X^{a/2}$. Choose $N_h$ with
$k(n)\ge h$ whenever $n\ge N_h$. Discard the first $N_h$ integers and
those below $\sqrt X$. Every remaining nonexceptional integer satisfies

$$
P(T_j(n))\le P(T_h(n))\le X^{a/2}\le n^a
\qquad(j\ge k(n)).
$$

Consequently the upper density of failures is at most $\delta$. Letting
$\delta$ decrease to zero gives density zero for the failure set $B_a$.

## A single set for all tolerances

For integers $r\ge1$ set $B_r^*=B_{1/r}$. These sets increase with $r$.
Choose strictly increasing integers $M_r\ge2$ so that the fraction of
$B_r^*$ among $1,\ldots,N$ is at most $1/r$ whenever $N\ge M_r$.
On each block $[M_r,M_{r+1})$ delete the members of $B_r^*$. If
$M_r\le N<M_{r+1}$, every deleted integer up to $N$ lies in $B_r^*$,
including deletions in the earlier blocks. Hence the proportion deleted
is at most $1/r$. The retained set has density one and the supremum of
the logarithmic ratio there is bounded by $1/r$ on block $r$, as claimed.

This is a subpower bound. It gives neither a sharp rate nor a distribution
law for the largest prime factor.
