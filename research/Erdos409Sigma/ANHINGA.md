# Reduced coefficient heights along integral quartic paths

Use the [quartic path hypotheses and notation](ALBATROSS.md). For a nonzero rational $x=a/b$ in lowest terms write $H(x)=|ab|$. Given a path of $K=n+1$ transitions with common leading coefficient $L$ and base slopes $c_i$, put
$$
b_i=L/c_i^4,\qquad H_i=H(b_i),\qquad
V=\prod_{i=0}^{n-1}H(g_i/g_{i+1}),\quad
g_i=\gcd(|c_i|,|c_{i+1}|).
$$

There is an absolute $J$ such that [every such path satisfies](SigmaAnhingaAll.lean#L1022)
$$
K\le J+571200\left\lceil\log_2\left(\left\lceil\log_2 H_0\right\rceil\right)\right\rceil.
$$
Here the integer ceiling logarithm at zero is defined as zero. Unlike the bound in terms of $|L|$, this estimate is invariant under multiplying every slope by the same nonzero integer and $L$ by its fourth power.

## Divisibility

Suppose $L=G^4 M$ for nonzero integers $G,M$, and the [terminal splitting condition](SigmaRedpollAll.lean#L146) holds. This means that $G$ divides the final slope and the derivative of the final quadratic cofactor at the sample, and $G^2$ divides the leading coefficient of that cofactor. For $0\le i\le j\le K$ we prove

* [$H_j\mid H_i M^2$](SigmaAnhingaAll.lean#L789),
* [$H(c_i/c_j)^2\mid H_i M$](SigmaAnhingaAll.lean#L799),
* [$V^4\mid H_0^3 M^5$](SigmaAnhingaAll.lean#L910).

The [suffix theorem](SigmaAlbatrossAll.lean#L506) supplies a splitting with $(1000 |M|)^8\le V$ for all sufficiently long paths. Thus $V<H_0$. Applying the [cost estimate](SigmaLoftAll.lean#L1240) proves the stated length bound.

## Local argument

Fix a prime $p$. Write $C_i=v_p(c_i)$, $\lambda=v_p(L)$, and $e=v_p(M)$. If $s_i$ denotes the cofactor derivative at the sample, [backward propagation](SigmaAnhingaAll.lean#L139) gives a $j$ with $p^j\mid s_i$ and
$$
\lambda\le\max(j+3C_i,2j+2C_i)+e.
$$
The same error works at every row, including when the derivative vanishes. Combining descent and ascent inequalities with the valley property of the adjacent minima gives the [uniform bound](SigmaAnhingaAll.lean#L686)
$$
|4C_j-\lambda|\le |4C_i-\lambda|+2e \qquad(i\le j).
$$
This is the first divisibility statement prime by prime. Summing the variation of $\min(C_i,C_{i+1})$ after translating its lower bound gives the third.

When $p\nmid6M$, let $g=v_p(G)$. Each [transition](SigmaAnhingaAll.lean#L1083) is stationary, reflects the order across $g$, or enters $g$ from below. A rise above $g$ [returns immediately](SigmaAnhingaAll.lean#L1099) to its starting order. The [valuation of $H_i$](SigmaAnhingaAll.lean#L1150) keeps its initial value until it becomes zero and stays zero.

The initial reduced height can still vary between paths. An absolute length bound and the [R2.H2 termination claim](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) remain open here.

## Reproduction

Run the checker in this directory against a built Mathlib checkout. Add the optional packages flag when dependencies live outside Mathlib.

~~~sh
python3 check-anhinga.py --lean /path/to/lean/bin/lean --mathlib /path/to/mathlib4
~~~

The [Lean 4.33.1 log](checks/anhinga-4.33.1.log) and [Lean 4.34.1 log](checks/anhinga-4.34.1.log) record independent builds and kernel replays. Both use the same new source. As in the preceding checker, the earlier SigmaIvy.light uses a proof-only compatibility rewrite on Lean 4.33.1.
