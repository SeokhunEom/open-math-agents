# Prime chains along moving affine functions

Write $X_i=a_i q_i^2$ and $\Phi(x)=x^2+x+1$. Assume

$$N<q_i,a_i\text{ prime},\quad X_i\le N^5,\qquad X_{i+1}+1=(a_i+1)\Phi(q_i).$$

The bounds below use the [Run](SigmaDriftAll.lean#L598) conditions. These also explicitly exclude $3\mid q_{i+1}$, automatic for $N\ge3$. Fix any positive integer $h$. All thresholds on $N$ depend only on $h$.

## Results

* Prescribe arbitrary rational affine functions $a_i=m_i q_i+z_i$ at each row. Slopes may be zero. For $32h$ transitions, a [single list of at most $N^{1/h}$ exact pairs](SigmaDriftAll.lean#L669) hits every compatible chain at some nonterminal row.
* For $64h$ transitions there are [at most $N^{1/h}$ distinct starting pairs](SigmaDriftAll.lean#L1012) on a prescribed sequence of graphs. This also bounds the number of distinct full records through those transitions, since the starting pair determines every subsequent pair by prime factorization.
* There is a [directed version](SigmaDriftAll.lean#L682). For every ordered pair of affine functions, prepare one list of at most $N^{1/h}$ exact pairs. For **any** finite directed graph of allowed transitions between affine functions, take the union over its edges. The union meets every compatible walk of $32h$ transitions. This avoids enumerating the walks. The function chosen for a shared row must be the same in the two incident edges.

All coefficients can change with $N$, without any height assumption. The [earlier single-line estimate](SKEW.md) gave exponent $2/3+o(1)$ on the input line of two transitions.

## Local estimate and singular growth

Take one edge from $(q,a)$ to $(r,b)$ and one prescribed graph at each endpoint. Write $B=\lfloor N^{1/(8h)}\rfloor$ and $d=16h$. We take $N$ sufficiently large that $B\ge36$, $B\ge2d$ and $B^d\ge N$.

Consider $M<r\le BM$ with $M\ge N$. In a window of length $M$ for $q$, take the primitive integral parametrization

$$q=Q+ut,\quad a=H+vt,\quad F(t)=(H+vt+1)\Phi(Q+ut)-1.$$

The minimum input base provides the anchor. With at least two samples, $|Q|,|H|,|u|,|v|\le N^3$ and all parameters satisfy $0\le t\le M$. If the cubic discriminant is nonzero, the [window estimate](SigmaSkewAll.lean#L622) gives at most $M^{1/d}$ inputs because $r^2\mid F(t)$. This works for horizontal graphs too, where [the discriminant](SigmaDriftAll.lean#L322) is $-(H+1)^3(3H-1)$.

In the remaining case let $w$ be the rational double or triple root. Outside the two unit parameters, the [primitive factor argument](SigmaSkewAll.lean#L883) gives

$$r=|\operatorname{den}(w)(t-w)|.$$

Put $Q+uw=x/y$ in lowest terms with $y>0$, and $D=x^2+xy+y^2$. The [stationary equations](SigmaDriftAll.lean#L85) give

$$D(H+vw+1)=y^2,\qquad vD^2=-(2x+y)y^3u.$$

Since $u,v$ are coprime the first equation and the definition of $x/y$ give [a denominator bound](SigmaDriftAll.lean#L135) $\operatorname{den}(w)\mid yD$. Since $\gcd(y,D)=1$, the second gives $D^2\mid (2x+y)u$. Squaring $3y^2=4D-(2x+y)^2$ shows [that $D^2\mid 9u$](SigmaDriftAll.lean#L18). As both $y$ and $|x|$ are at most $2D$,

$$r\le \frac{D}{u}|yq-x|\le \frac{4D^2q}{u}\le 36q.$$

This [bound](SigmaDriftAll.lean#L212) is uniform in the graph and the scale. The sign of the linear factor determines an output line. Unless it has the prescribed output slope, its intersection with the prescribed graph contributes at most one input, since $r$ determines $t$ on that branch. Thus [at most four samples](SigmaDriftAll.lean#L277) in the singular case fail to have both the growth bound and a rational affine deformation with the prescribed slopes.

## Two-step decrease

Only consider inputs with $q\le B^2r$. Then $q\le B^3 M$. For each [scale](SigmaDriftAll.lean#L411) this costs at most $(B^3+1)B^2\le B^6$ exceptional pairs, since $M\le N^2\le B^{2d}$. Use $M=NB^j$ for $0\le j<d$. The [list for each edge](SigmaDriftAll.lean#L471) has size at most $B^7$. At every transition off the list,

* either $q>B^2r$,
* or $r\le36q$ and there is an affine deformation with matching slopes.

Two successive deformations would contradict the [two-row theorem](SigmaSkewAll.lean#L722). Thus [in every two steps](SigmaDriftAll.lean#L537) off the lists, $q_i>Bq_{i+2}$. After $2d$ steps this gives $q_0>B^d q_{2d}>N^2$, contradicting the box. A prescribed word uses at most $2d\le B$ edges, so the union contains at most $B^8\le N^{1/h}$ pairs.

## From a hit to all starting pairs

For a given output $Y$, an earlier pair $(q,a)$ must have $\Phi(q)\mid Y+1$. Each divisor [specifies at most one pair](SigmaDriftAll.lean#L847). Allow a stationary step to account for varying lengths. Since $Y+1\le N^5+1$, the elementary divisor estimate gives a uniform subpower bound. [For fixed depth](SigmaDriftAll.lean#L938) this remains true for the entire set of possible ancestors. Apply the word bound with $2h$ in place of $h$ and pay for the ancestors with the remaining exponent.

## Exact reformulations

For the full [admissibility conditions](SigmaSieveAll.lean#L1614) of [PR 288062](https://github.com/lefttosolve2/open-math-agents/pull/288062), H1 there is equivalent to each of the following.

1. [Starting pairs](SigmaDriftAll.lean#L978). For some $L>0$ and $d\ge0$, at each sufficiently large $N$ there is a set $S$ of size satisfying $|S|^{d+1}\le N^d$ containing the first pair of every $L$-transition chain. The backward estimate converts a common hitting list into such a list of starts.
2. [Directed graphs](SigmaDriftAll.lean#L802). For some $L>0$ and $d\ge0$, at each sufficiently large $N$ there is a directed graph of rational affine functions with edge set $E$ satisfying $|E|^{d+1}\le N^d$. Every $L$-transition chain must have a segment of $64(d+1)$ transitions compatible with a walk in this graph. Union the lists above at $h=2(d+1)$. In the converse direction each exact pair determines a walk of constant functions by following the chain. Increasing the exponent parameter and requesting more transitions absorbs this fixed length.

The existence of the lists or the graphs remains open. In particular the argument does not assume that the initial prime pairs all lie on previously specified lines.

## Verification

The [axiom reports](checks/SigmaDriftAll.axioms.txt) and [replay](checks/replay-drift.log) use the Lean 4.34.1 [reproduction procedure](README.md#reproduction), including the relative Jacobian estimate used in the [polynomial sieve](SIEVE.md).
