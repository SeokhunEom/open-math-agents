# Polynomial continuation after one visit

An admissible sequence of length $K$ has $K+1$ rows of primes $q_i,a_i>N$ with $X_i=a_iq_i^2\le N^5$ and
$$
X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
There are no residue or distinctness assumptions in the results below.

## From one graph

Fix integers $d,K,h$ with $K,h>0$. At each sufficiently large $N$ take any rational polynomials $Q,A$ with $2\deg Q+\deg A\le d$. Their heights may be arbitrarily large. Consider sequences whose first row satisfies
$$
(q_0,a_0)=(Q(t),A(t)),\qquad t=\min(q_0,a_0).
$$
There is [one list of at most $N^{(2h+1)/(3h)}$ exceptional starting pairs](SigmaContinuationAll.lean#L1152), and at most $N^{1/(6h)}$ paths of rational polynomials. Every sequence starting off the exceptional list is realized by one of these paths. Thus for a common choice of path and at this same $t$ we have
$$
(Q_0,A_0)=(Q,A),\qquad (Q_i(t),A_i(t))=(q_i,a_i),\qquad
A_{i+1}Q_{i+1}^2+1=(A_i+1)(Q_i^2+Q_i+1).
$$
The last equality is a polynomial identity. The [weighted degree](SigmaContinuationAll.lean#L1106) is constant along this path. There is no requirement that any later pair lie on the initial graph or on any predetermined collection of graphs. For example $h=4$ gives at most $N^{3/4}$ exceptional input pairs and at most $N^{1/24}$ paths. The existence of these paths is the remaining obstruction.

## General form

The [continuation theorem](SigmaContinuationAll.lean#L982) starts with just a polynomial $P\in\mathbb Q[X]$ of degree at most $d$. The input parameter $1\le t\le N^2$ is arbitrary and $X_0=P(t)$. There are at most $N^{1/h}$ polynomial paths and an exceptional set of parameters meeting **every** interval $[u,u+N]$ in at most $N^{1/h}$ points. Off the set, a path realizes the sequence with $A_0Q_0^2=P$. The path list and exceptional set are common to all windows. The proof gives an [explicit Lean formulation](SigmaContinuationAll.lean#L911).

### One row

At the marked parameters $P(t)=br^2\le N^5$ with $r,b$ prime and $r>N$. If there are at most $d$ parameters, put them all on the exceptional list. Otherwise integer values at $d+1$ nodes give a common denominator
$$
0<v\le N^{d(d+1)},\qquad F=vP\in\mathbb Z[X].
$$
The [interpolation argument](SigmaContinuationAll.lean#L377) removes one node at a time and multiplies each divided difference by the product of the remaining distances to that node. Every integer factor of $F$ has degree at most $d$ and absolute value at most $N^{d(d+1)+5}$ at the samples. This [bounds its coefficients](SigmaContinuationAll.lean#L122) by a fixed power of $N$.

* The primes above $N$ dividing the leading coefficient of $F$ form a bounded list. Any other possible $r$ divides $G(t)$ for one of [at most $d$ positive-degree irreducible factors](SigmaContinuationAll.lean#L57).
* If $G^2$ does not divide $F$, write $F=GH$. [Elimination](SigmaContinuationAll.lean#L178) for $(G,H)$ and $(G,G')$ gives a bounded list of primes above $N$ outside which $r^2\mid G(t)$ and $r\nmid G'(t)$. The [univariate sieve](SIEVE.md) bounds the exceptional parameters from these simple factors in each window. The primes on the bounded lists are retained as **constant** polynomial branches.
* If $G^2$ divides $F$ then $G(t)^2\mid vbr^2$. Since $b$ is prime and $r\mid G(t)$ one has [$|G(t)|=ur$ for some $u\mid v$](SigmaContinuationAll.lean#L29), even if $b=r$. Thus $r$ is the value of $\pm G/u$, with square dividing $P$ over the rationals. The divisor bound gives subpower cost for this list as well.

The [branches theorem](SigmaContinuationAll.lean#L653) combines these alternatives. Each possible base polynomial $R$ determines the cofactor polynomial $P/R^2$. Its value is forced by $r\ne0$.

### Further rows

The [degree bound](SigmaContinuationAll.lean#L782) passes to the next state polynomial. Apply the shorter path statement separately to each first frame. Both the number of paths and the local exceptional counts remain subpower because $K$ is fixed. The parameter never changes. To attach the prescribed first graph, use its output polynomial as the input to this result. The bound $t^3\le N^5$ for the smaller prime allows [summing over windows](SigmaContinuationAll.lean#L1044) with $6h$ in place of $h$.

## Reproduction

The [source](SigmaContinuationAll.lean) uses the earlier algebraic and sieve arguments with the OpenAI Vojta library. See the [53 axiom reports](checks/SigmaContinuationAll.axioms.txt), the [complete replay](checks/replay-continuation.log) on Lean 4.34.1 and the [reproduction instructions](README.md#reproduction).
