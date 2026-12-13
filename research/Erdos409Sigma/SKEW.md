# A uniform bound on moving lines

Let $q,a,r,b,s,c$ be primes larger than $N$. Write $\Phi(x)=x^2+x+1$ and assume

$$aq^2,br^2,cs^2\le N^5,\qquad br^2+1=(a+1)\Phi(q),\qquad cs^2+1=(b+1)\Phi(r).$$

For any positive integer $h$, all sufficiently large $N$ and **every** rational affine line $a=mq+z$ with $m\ne 0$, let $S$ be a set of distinct starting pairs on the line satisfying these conditions. Then

$$|S|^{3h}\le N^{2h+1}.$$

The [theorem](SigmaSkewAll.lean#L1164) is uniform in $m,z$. The Lean statement requires $3\nmid r$, automatic for $N\ge 3$. No further residue restrictions or inequalities between the two primes in a pair are needed.

## Parameter and discriminant

Split according to which coordinate is smaller. Within either part, anchor at a point $(Q,H)$ with least first coordinate. Write $m=v/u$ with $u>0$ and $\gcd(u,v)=1$. All pairs [are of the form](SigmaSkewAll.lean#L146)

$$q=Q+ut,\qquad a=H+vt,\qquad t\in\mathbb Z_{\ge0}.$$

If there are at least two points, the absolute values of all four coefficients are at most $N^3$. The [parameter bound](SigmaSkewAll.lean#L224) is $t^3\le N^5$ since one coordinate stays below $N^{5/3}$ throughout this part, including at the anchor. This also works when $v<0$.

Form the cubic

$$F(t)=(H+vt+1)\Phi(Q+ut)-1=At^3+Bt^2+Ct+D,\qquad A=vu^2\ne0.$$

Suppose its discriminant $\Delta$ is nonzero. At a marked input $F(t)=br^2$. If $r$ divides $F'(t)$ then $r\mid\Delta$. For large $N$ the bound $|\Delta|\le N^{80}$ leaves at most 80 possible primes. [Primitivity](SigmaSkewAll.lean#L429) ensures $F$ is nonzero as a polynomial modulo each prime. For $u=0$ modulo that prime either the linear coefficient survives or the constant term is $-1$. When $u$ is a unit, a vanishing leading coefficient forces $v=0$ modulo the prime, so either the quadratic coefficient survives or the constant term is $-1$. Thus there are [at most 240 critical inputs](SigmaSkewAll.lean#L496) in an interval of length $N$.

Apply the [polynomial sieve](SIEVE.md) to the remaining positive inputs, representing each signed coefficient by a difference of positive parameters. The anchor $t=0$ costs at most one more point. This gives a [subpower count](SigmaSkewAll.lean#L622) in each interval. The [number of intervals](SigmaSkewAll.lean#L673) is at most $\lfloor N^{2/3}\rfloor+1$.

## The singular case

If $\Delta=0$, there is a [rational repeated root](SigmaSkewAll.lean#L24) $w=n/d$ in lowest terms. Write

$$F(t)=(t-w)^2(At+B+2Aw),\qquad L(t)=dt-n.$$

Since $L(t)$ is coprime to $d$, the integer $L(t)^2$ divides $F(t)$ even at primes dividing the leading coefficient. Thus [either](SigmaSkewAll.lean#L111) $|L(t)|=1$ or $|L(t)|=r$. The first alternative costs [at most two inputs](SigmaSkewAll.lean#L904). On each remaining sign branch

$$r=\pm L(t),\qquad b=(At+B+2Aw)/d^2.$$

These are two affine functions with nonzero slopes. The first transition [holds identically](SigmaSkewAll.lean#L867) along the input and output lines. If the next transition also admitted an affine deformation in the direction of this output line, we could [match the parameters](SigmaSkewAll.lean#L722) at the middle row. The [two-row obstruction](SigmaFlatAll.lean#L488) then gives a contradiction using that $b,r$ are odd and $3\nmid r$.

Count the actual pairs on each output line, splitting by orientation again. A nonsingular output frame obeys the previous window estimate. In a singular output frame only its two unit inputs can survive. The [pullback](SigmaSkewAll.lean#L1043) is injective within each sign because $r$ determines $t$. This [completes the singular case](SigmaSkewAll.lean#L1084).

## A common list allowing lines

In the full prime chains of [PR 288062](https://github.com/lefttosolve2/open-math-agents/pull/288062), the [flexible list statement](SigmaSkewAll.lean#L1474) is [equivalent](SigmaSkewAll.lean#L1486) to H1. With fixed $L>0$ and $d\ge0$, at each sufficiently large $N$ allow two lists

$$|A|^{d+1}\le N^d,\qquad |\mathcal F|^{3(d+1)}\le N^d.$$

The list $A$ records ordered pairs of consecutive minima. The family $\mathcal F$ consists of rational lines of nonzero slope and coordinate tests $q=x$ or $a=x$. A single test with key $x$ may cover both axes. A chain must hit at least one of the following at some index $i$ with $i+3\le L$.

* Its consecutive minima at $i,i+1$ belong to $A$.
* The pair at $i$ lies on a listed line of nonzero slope, or passes a coordinate test with key different from its minimum.
* Both pairs at $i,i+1$ pass listed tests or lie on listed lines.

For a coordinate test away from its exceptional minimum, the larger coordinate is fixed. [Apply the fiber sieve](SigmaSkewAll.lean#L1209) to the smaller coordinate in intervals of length $N$. Thus [each entry](SigmaSkewAll.lean#L1290) has a short list of exact pairs apart from a single possible minimum. Convert each exact pair to its two consecutive minima by unique factorization. When two successive exceptional minima occur, use the two keys. The [union estimate](SigmaSkewAll.lean#L1416) gives a single list of at most $N^{(12d+11)/(12d+12)}$ consecutive minimum pairs. Conversely the two-minimum formulation already implies the flexible one by taking the line family empty and requesting two extra transitions.

This does not establish that the required lists exist. R1.H2, R2.H1 and R2.H2 remain open here.

## Verification

[Reproduction](README.md#reproduction) uses Lean 4.34.1 and the dependencies of the polynomial sieve. See the [axiom reports](checks/SigmaSkewAll.axioms.txt) and [kernel replay](checks/replay-skew.log). The catalog reduction is independent of these modules.
