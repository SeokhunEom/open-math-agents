# Three prime pairs in a plane

For $N\ge 2$ let $(q_i,a_i)$, $0\le i\le 2$, be pairs of distinct primes exceeding $N$, with $q_i\equiv 2\bmod 3$, $a_i\equiv 1\bmod 12$, $a_i q_i^2\le N^5$. Put $\Phi(x)=x^2+x+1$ and impose

$$a_{i+1}q_{i+1}^2+1=(a_i+1)\Phi(q_i),\qquad i=0,1.$$

The record is $(q_0,q_1,q_2,a_0,a_1,a_2)$ in $\mathbb Q^6$.

* [Every affine line](SigmaFlatAll.lean#L1134) contains at most three records.
* [Every linear plane](SigmaFlatAll.lean#L1069) contains at most eight records. In particular there are at most eight [first pairs of differences](SigmaFlatAll.lean#L1126) on a plane.

These bounds are uniform in the coefficients of the line or plane. The proof uses only the [weaker conditions](SigmaFlatAll.lean#L1107) on the entries indicated in the file. [H3 in PR 285538](https://github.com/lefttosolve2/open-math-agents/pull/285538) allows arbitrary fixed dimension and controls differences alone. It remains open.

## An obstruction to affine variation

If four points on a line satisfy the two equations, [both hold identically](SigmaFlatAll.lean#L547) as cubics in the line parameter. This step uses the four-root lemma from [this Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/47583886fc5d1cd6d437f2e13443badd31c0e694/proofs/opg-extremal-4-neighbour-bootstrap-percolation-in-the-hypercube.R2.H1.lean#L147-L157) via the Left to Solve wiki.

Write one record as $(x,y,z,a,b,c)$. Let $u,v,w,h,k,l$ be the six slopes. The cubic and quadratic coefficients show that the three base slopes are either all zero or all nonzero. In the first case the [congruence recovery lemma](SigmaFlatAll.lean#L267) fixes $a$ once $x,y,z$ are given. Then the equations fix $b,c$.

In the second case evaluate the first transition at the parameter $-y/v$ where the next base vanishes. Put $r=x-uy/v$. The double root [determines the point and slope](SigmaFlatAll.lean#L454) by

$$(a+1)\Phi(r)^2=\Phi(r)-(2r+1)(x-r),\qquad (h/u)\Phi(r)^2=-(2r+1).$$

Write $r=m/n$ in lowest terms with $n>0$, $D=m^2+mn+n^2$, $L=2m+n$. Clearing denominators gives $D^2(a+1)=n^2(D-L(nx-m))$. As $\gcd(D,n)=1$, we have $D\mid L(nx-m)$. From $4D-L^2=3n^2$ we also have $D\mid 3(nx-m)$. Consequently

$$3(h/u)(x-r)^3=-3L(nx-m)^3/D^2\in\mathbb Z.$$

The leading coefficient gives $h u^2=k v^2$. Thus the same integer is [exactly $3(k/v)y^3$](SigmaFlatAll.lean#L477).

But the second transition gives the two analogous equations at its own root, this time with the unshifted input $y,b$ and slope $k/v$. For its primitive $m,n$, integrality of $3(k/v)y^3$ means $D^2\mid 3L(ny)^3$. Together with $D\mid L(ny-m)$ this [forces $D\mid 27$](SigmaFlatAll.lean#L73). The primitive norm cannot be divisible by nine. The possibilities $D=1,3$ [contradict](SigmaFlatAll.lean#L135) positivity, oddness of $y,b$ and $3\nmid y$. This proves [rigidity for two transitions](SigmaFlatAll.lean#L488) without a bound on the slopes.

## Eliminating the scale in a linear plane

Suppose nine distinct records lie in one plane. [Normalize](SigmaFlatAll.lean#L982) by multiplying each record by its reciprocal first coordinate $s$. The normalized points lie on an affine line $p+t d$ in this plane. Denote the six coordinate polynomials of degree at most one by $W,Y,Z,U,V,J$, in that order. Put

$$A=W+U,\quad B=Y+V,\quad D=VY^2-UW^2,\quad E=JZ^2-VY^2.$$

At each sample we have $D=s(s+W)A$ and $E=s(s+Y)B$. Subtracting after clearing the linear factors determines $s$ by

$$T=(Y-W)B,\qquad P=AE-BD,\qquad Q=AT,\qquad s=P/Q.$$

Here $Q$ does not vanish since consecutive prime bases differ and the four entries in the two sums are positive. Hence the nine parameters $t$ must be distinct. Substitution gives

$$P(P+WQ)-DTQ=0.$$

This polynomial has [degree at most eight](SigmaFlatAll.lean#L843), so it vanishes identically. Thus $AP(P+WQ)=DQ^2$. Upon reducing $P/Q$, the square of its denominator divides $A$. This forces a constant denominator. The identity $s(s+W)A=D$ then [forces degree at most one](SigmaFlatAll.lean#L776) for $s$, since $D$ has degree at most three. Dividing $p+t d$ by this affine scale [puts the original records on an affine line](SigmaFlatAll.lean#L1005). This contradicts the bound of three.

## Reproduction

[SigmaFlatAll.lean](SigmaFlatAll.lean) imports only Mathlib. Use [Mathlib for 4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) or [Mathlib for 4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

~~~sh
python3 check-flat.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/mathlib4
~~~

For a Lake dependency add `--packages /path/to/project/.lake/packages`. The script checks the digest, compiles with warnings as errors, compares [53 axiom reports](checks/SigmaFlatAll.axioms.txt) and runs leanchecker. See [4.33.1](checks/flat-4.33.1.log) and [4.34.1](checks/flat-4.34.1.log).
