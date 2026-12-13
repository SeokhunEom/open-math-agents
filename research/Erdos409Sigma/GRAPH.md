# Affine lines with a free initial cofactor

Consider the [three transitions](SigmaGraphAll.lean#L1573)

$$a_{i+1}q_{i+1}^2+1=(a_i+1)D(q_i),\qquad D(x)=x^2+x+1,\qquad 0\le i<3.$$

Take $N\ge2$. In each of the four pairs, $a_i,q_i$ are distinct primes above $N$, $a_i q_i^2\le N^5$, $a_i\equiv1\bmod12$ and $q_i\equiv2\bmod3$. The [observation](SigmaGraphAll.lean#L1827) is

$$(q_0,q_1,q_2,q_3,\ a_1-a_0,a_2-a_0,a_3-a_0).$$

The implementation pads the last block by a zero. Equivalently one can observe $q_0$ and the three pairs of successive differences. Fix an arbitrary affine line in these coordinates, possibly a single point. Its coefficients may depend on $N$.

## Bounds

* For each $d>0$ the number $M$ of [distinct records of all four prime pairs](SigmaGraphAll.lean#L1865) on the line satisfies $M^d\le C_d N$. The constant is uniform in the line. See [Small and its power estimate](SigmaGraphAll.lean#L1080).
* For [a collection of $L$ lines](SigmaGraphAll.lean#L1910), the possible first pairs $(q_1-q_0,a_1-a_0)$ lie in a single list $T$ with $|T|^d\le L^d C_d N$.
* More generally, suppose a chain of any length has some three consecutive transitions whose observation belongs to this collection. If $L^{h+1}\le N^h$ for a fixed natural $h$, then for sufficiently large $N$ the [same list](SigmaGraphAll.lean#L1943) can meet every such chain with $|T|^{3h+3}\le N^{3h+2}$. The covered position can depend on the chain.

The first base is retained. A condition on the three difference pairs alone leaves it free. The result does not establish the general H3 of [the proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/285538).

## From integer samples to a polynomial graph

When all bases are fixed, the first three determine the first cofactor by the [congruence and box bound](SigmaGraphAll.lean#L647), and hence the whole record. Otherwise [choose two records](SigmaGraphAll.lean#L1865) and a base coordinate on which they differ. Use its integer displacement from the first sample as $t$. All observed coordinates are affine functions of $t$ with common denominator $m$, the nonzero displacement between the two samples.

Put $X=q_0(t), Y=q_1(t), K=a_1(t)-a_0(t)$. The [first row](SigmaGraphAll.lean#L1472) gives

$$a_0(t)\,m^3(Y^2-D(X))=m^3(X^2+X-KY^2).$$

For positive integral $X$, $D(X)$ lies strictly between consecutive squares. Clearing denominators gives an integral cubic over a nonvanishing integral quadratic, each coefficient bounded by $N^{30}$. A constant denominator forces both base slopes to vanish since $2X+1$ is odd at the anchor. Then the cubic term also vanishes.

The [integer division argument](SigmaGraphAll.lean#L1368) gives two possibilities. Either at most four times the divisor count of a nonzero integer of absolute value at most $N^{256}$ samples occur, or $a_0(t)$ agrees on all samples with a polynomial of degree at most two. For a linear denominator, use the numerator evaluated at its root after clearing denominators. For a quadratic $at^2+bt+c$, pseudo-division gives a linear remainder $jt+k$. The denominator divides $ak^2-bjk+cj^2$. If this vanishes but the remainder is nonzero, the [other factor](SigmaGraphAll.lean#L1243) $ajt+bj-ak$ divides $j^2$. Each signed divisor has at most two preimages.

## Three identities cannot move

In the polynomial case all four cofactors have the same quadratic coefficient. [Five samples](SigmaGraphAll.lean#L1539) make each transition an identity of degree at most four. The [affine case](SigmaGraphAll.lean#L877) follows from the double-root argument in [the plane bound](FLAT.md).

If the quadratic coefficient is nonzero, comparing fourth-degree terms forces every base slope to have the same absolute value. A moving base can be used as the local variable $x$. In a transition the next base has the form $w(x-r)$ for $w=\pm1$ and an integer $r$ of absolute value at least six. Indeed consecutive bases are distinct and congruent modulo six. Write $H$ for the common quadratic coefficient in these new variables. Define

$$\beta(r)=-\frac{2r+1}{D(r)^2},\qquad
\gamma(r)=-\frac{r^3(r+2)}{D(r)^2},\qquad
\delta(r)=-\frac{3r(r+1)}{D(r)^2}.$$

The [input cofactor](SigmaGraphAll.lean#L237) must be $H(x-r)^2+\beta(r)x+\gamma(r)$. For consecutive offsets $r,s$ the common cofactor gives

$$H(s^2-D(r))=\delta(r)-\gamma(s)\ge3/4,\qquad
 H(2s+w(2r+1))=\beta(s)-w\beta(r).$$

Positivity at an actual input [forces $H>0$](SigmaGraphAll.lean#L101). Apply the same equations to offsets $s,t$. Now $t^2>D(s)$, the factor multiplying $H$ in the linear equation is an odd integer, and the cubic decay of $\beta$ gives [$H|s|^3\le10$](SigmaGraphAll.lean#L143). Together these imply $3|s|^3/4\le10(s^2-D(r))$, [impossible](SigmaGraphAll.lean#L161) since $D(r)\ge31$. This [rules out all moving graphs](SigmaGraphAll.lean#L997) and finishes the [sample bound](SigmaGraphAll.lean#L1694).

## Reproduction

[SigmaGraphAll.lean](SigmaGraphAll.lean) imports only Mathlib. Use [Mathlib for 4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) or [Mathlib for 4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

~~~sh
python3 check-graph.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/mathlib4
~~~

For a Lake dependency add `--packages /path/to/project/.lake/packages`. The script checks the digest, compiles with warnings as errors, compares [93 axiom reports](checks/SigmaGraphAll.axioms.txt) and runs leanchecker. See [4.33.1](checks/graph-4.33.1.log) and [4.34.1](checks/graph-4.34.1.log).
