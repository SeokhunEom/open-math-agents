# Changes of residue class in prime chains

Suppose that a chain of $k$ transitions consists of prime pairs $q_i,a_i>N$ with

$$a_i q_i^2\le N^5,\qquad a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1),\qquad a_i\equiv1\bmod4\quad(i<k).$$

Call $i$ a change if $q_i\not\equiv q_{i+2}\pmod4$. We obtain two partial results for the [signed difference problem](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). Both use common lists chosen before the chain. Neither requires an upper bound on coefficient heights.

## Three marked rows

Fix $K\ge3$ and $n$. For all sufficiently large $N$, let $\mathcal D$ be any family of at most $N^{1/60}$ nonzero plane equations with integer coefficients and degree below $n$ in each variable. Mark a row when $(q_i,a_i)$ solves one of them.

[**SigmaSchedule.three**](SigmaSchedulePaper.lean#L49) gives a single set of at most $N^{47/48}$ signed differences. Take $k=K+2$, require $q_1,q_2\equiv2\bmod3$, and suppose

* the first three rows are marked, possibly by different equations,
* there are changes $i,j,l$ with $4\le i$, $i+4\le j$, $j+5\le l$ and $l+6\le K$.

Then **one of the first three** differences $(q_{t+1}-q_t,a_{t+1}-a_t)$ belongs to the set. For example, with 21 transitions it suffices to see changes at rows 4, 8 and 13. The input conditions on marks and changes remain open for a general chain.

## A chart at every row

With just Mathlib, [**SigmaFlank.graphs**](SigmaFlankPaper.lean#L440) gives a set of at most $N^{1247/1248}$ signed differences for any list of at most $N^{1/52}$ [charts](TURNING.md) over the rationals, each of the form $a=P(q)$ of degree two or three, or $q=Q(a)$ of degree two. Each row must be on some chart, with natural input. Here $k$ is arbitrary, and only $2\le i$, $i+4\le j$, $j+5\le l$ and $l+6\le k$ are required. The hit can be at any one of the $k$ transitions.

## Why the residue test works

A [recorded polynomial walk](SigmaFlankPaper.lean#L347) with $N\ge22$ cannot have such a pattern. In degree four the interior bases are all equal modulo four. In degree five, an internal quadratic base chart is a reversal.

1. [Every base](SigmaFlankPaper.lean#L221) from row 2 strictly before any internal reversal is three modulo four. For a reversal with a successor reversal this follows from [the observed sum](VALLEY.md). For a cubic before the next reversal, the leading two coefficients vanish modulo four. This propagates backwards at odd slopes. An even slope would be incompatible with the terminal coefficients, and a slope with a pole would need an immediately preceding even slope or violate the conditions at a reversal.
2. Thus after a change at $i$ the remaining interior rows beyond $i+2$ are cubic. On a stretch of four unit slopes [the bases two apart agree](SigmaFlankPaper.lean#L70) modulo four. Indeed, if $L,B$ are the two highest coefficients then $q+1\equiv L+B\bmod4$ at an ordinary step with $L,B$ even. The next base increases by the next $L$ modulo four and the residue of $L$ is unchanged.
3. A second change forces a contraction near that row. The [slope theorem](HINGE.md) excludes further contractions. This [prevents a third separated change](SigmaFlankPaper.lean#L319).

For the first result use the [three-row reduction](RIGIDPATHS.md) to extract a walk starting at one of the first three rows or an exceptional pair. The margins on the indices ensure that the three changes remain visible after shifting. For the second use [the common exceptional set](SigmaTurningAll.lean#L1680) for adjacent charts. A prime pair determines its successor uniquely whenever one exists, so taking differences does not increase cardinality.

## Verification

After the [prime sum check](VALLEY.md#verification), run

~~~sh
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/SigmaFlankPaper.olean" SigmaFlankPaper.lean
leanchecker --verbose SigmaFlankPaper
~~~

The same source passed on Lean 4.33.1 and 4.34.1. SHA-256 `61d4b22ea394bd01e6947d654395368037b51853ff2586fe2a47eff1916bc316`. The seven printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`.

The three-row application also uses the [pinned external library](README.md#reproduction). Use the arguments from the main verification command with `python3 check_schedule.py` in place of `python3 replay.py`, adding `--target SigmaSchedulePaper`. The checker selects 28 application modules and 916 external modules for Lean 4.34.1. The three-row file has SHA-256 `bb862c15824542418523a1808508d1d1493de40df0d91f41c5d3e91e5175a79a`.
