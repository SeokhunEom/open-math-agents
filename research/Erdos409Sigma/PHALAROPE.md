# A fourth-power lower bound from small affine relations

Take the [prime chains](SigmaAffinePrime.lean#L21) in [Erdős 409, R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). At each row $0\le i\le K$ we have distinct primes $a_i,q_i>N$ satisfying $a_i\equiv1\bmod12$, $q_i\equiv2\bmod3$ and $X_i=a_iq_i^2\le N^5$. The edges obey
$$
 X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$

Suppose $8\le D$ and $D^{2048}\le N$. On each edge suppose there are integers $d,u,v$ with $du\ne0$ and absolute values at most $D$ such that
$$
 d q_{i+1}=u q_i+v .
$$
They can vary with the edge. Write $s(k)=571200(k+15)$, $J(m)=s(m+3)+C$ and $j_0(m)=s(m+3)+4$, where [the absolute integer $C$](SigmaRedpollAll.lean#L466) is large.

For every integer $m\ge0$, [**SigmaPhalarope.fourth**](SigmaPhalaropeAll.lean#L372) proves that
$$
 K>J(m)+2 \quad\Longrightarrow\quad X_i>N^{4-2^{-m}}\quad(0\le i\le K).
$$
This applies even to the initial row. The [contrapositive](SigmaPhalaropeAll.lean#L398) gives an edge avoiding every such affine relation if any one row misses the bound. There is no further lower threshold for $N$.

Under the same length hypothesis, suppose also that $D^{600}a_i\le q_i^3$ at some $i\le K-2$. Then [**SigmaPhalarope.shrink**](SigmaPhalaropeAll.lean#L136) gives one integer $E$ with
$$
 1000^{2^{m+3}}\le N,\qquad E^{2^{m+3}}\le N .
$$
At **every** $j_0(m)\le j\le K-3$ the edge admits an affine relation of height at most $E$, and $a_j\le E q_j^2$, $q_j^2\le E a_j$.

## The integral polynomial result

Use the [quartic polynomial paths](LOFT.md) with integral primitive factors $A_i,Q_i$ of degrees two and one, common nonzero leading coefficient $L$ of $A_i Q_i^2$, and the same edge law as a polynomial identity. The [sample conditions](SigmaPetrelPaper.lean#L311) include prime values $a_i,q_i$ at one common nonnegative integer, $a_i\equiv1\bmod3$, $q_i\equiv2\bmod3$, $a_i\ge3$, $|L|<\min(a_i^2,q_i^2)$ and $q_i$ coprime to the slope of $Q_i$.

* [**SigmaRedpoll.negative**](SigmaRedpollAll.lean#L701) gives $K\le s(1)+C$ whenever $L<0$.
* If $K>J(m)$ then $L>0$ and [**SigmaRedpoll.square_order**](SigmaRedpollAll.lean#L1157) gives
$$
 q_j^{2-2^{-m}}<a_j<q_j^{2+2^{-m}}\qquad (j_0(m)\le j\le K).
$$
The [uniform version](SigmaRedpollAll.lean#L1088) supplies a common factor bounding both ratios to $q_j^2$, including the terminal row.

## A common scale along the path

Start with seven rows and the cost $W$ of their six slope overlaps as in [Loft](LOFT.md). The prime-by-prime divisibility conditions [propagate](SigmaRedpollAll.lean#L24) even through an increase in the slope valuation. From index four onwards this gives a single integer $G>0$ dividing the slopes and the linear coefficients of the quadratic factors, with $G^2$ dividing the quadratic coefficients. The [rescaled charts](SigmaRedpollAll.lean#L351) have
$$
 L=G^4 M,\qquad |M|\le 260\cdot5^{20}\operatorname{scaleCap}(W)^{104}=C_1 W^{24960}.
$$
Here $C_1$ is absolute. Reading the [cost estimate backwards](SigmaRedpollAll.lean#L407) across a stride of 571200 squares the lower bound for the cost. The final margin absorbs $1000 C_1$ by increasing the exponent to 24961. Since $24961<2^{15}$, after $s(k)$ steps and the final margin the [suffix estimate](SigmaRedpollAll.lean#L577) supplies a common rescaling with
$$
 (1000|M|)^{2^k}\le |L|.
$$

Write $c,d$ for two consecutive rescaled slopes, $b$ for the first rescaled quadratic coefficient, $x,y$ for the two base primes and $a$ for the first cofactor prime. The contact equations give
$$
 b c^2=M,\quad d^2\mid M,\quad |dx-cy|\le2|M|,\quad |ad^2-by^2|\le5|M|y.
$$
At $k=1$ we have $y>1000|M|$, forcing $b>0$. [Eliminating $y$](SigmaRedpollAll.lean#L798) yields $|ac^2-bx^2|\le23M^3x$. With $k=m+3$ the remaining errors fit inside a multiplicative factor $2M$ on all edges of the suffix. The [last edge](SigmaRedpollAll.lean#L1033) also controls the last row with a factor $48M^3$.

## Returning to the first prime sample

The extra hypothesis in the shrinking result enables the [quartic lift](RAZORBILL.md) through index $K-2$ with $0<|L|\le N$. Apply the common rescaling above. If $X_0\le N^4$ then the extra hypothesis already holds at zero. Put $j=j_0(m)$. We have $10j\le1000^{2^{m+3}}\le N$, and [relative growth](SigmaPhalaropeAll.lean#L284) gives $NX_{i+1}\le(N+5)X_i$. Thus [the first $j$ steps](SigmaPhalaropeAll.lean#L309) give $X_j\le2X_0$. The comparison at $j$ implies
$$
 N^4<q_j^4\le E X_j\le2E X_0,\qquad (2E)^{2^m}\le N.
$$
This gives the asserted lower bound at zero, hence at every row by monotonicity.

## Verification and scope

~~~sh
python3 check-phalarope.py --lean /path/to/lean --mathlib /path/to/built/mathlib
~~~

The script checks 74 modules and 1456 axiom reports in a fresh directory, including kernel replay. The two new source files are identical across Lean versions. The script handles the older dependencies as in [Razorbill](RAZORBILL.md). See the [4.33.1 log](checks/phalarope-4.33.1.log) and the [4.34.1 log](checks/phalarope-4.34.1.log).

Chains with larger states and chains without these small affine relations remain open. These results leave both the signed hitting problem and termination unresolved.
