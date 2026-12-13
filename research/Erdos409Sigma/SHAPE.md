# A bound for a family of six records

Let $N\ge6$. In a chain of six records $(q_i,a_i,X_i)$ assume

* $q_i,a_i>N$ are prime, $q_i\equiv2\bmod 3$ and $a_i\equiv1\bmod 3$,
* $X_i=a_i q_i^2\le N^5$,
* $X_{i+1}+1=(a_i+1)(q_i^2+q_i+1)$ for $0\le i<5$.

Fix any rational linear subspace $V\subseteq\mathbb Q^{18}$ of dimension at most three. The [main theorem](SigmaShapeAll.lean#L1249) bounds the number of possible triples $(X_0,q_1-q_0,a_1-a_0)$ by **4096** when the six records form a vector in $V$. For a [finite collection](SigmaShapeAll.lean#L1257) of such spaces, at most 4096 times the number of spaces suffices for a list of first difference pairs. There are no coefficient bounds on the spaces.

## Three bases suffice

If $p\equiv2\bmod 3$ is prime, then $p$ is coprime to every $x^2+x+1$. A root would be a cube root of unity modulo $p$, hence equal to one, which would require $p=3$. For two chains with equal $q_0,q_1,q_2$, subtract the two equations at index one, then those at index zero. [Coprime cancellation](SigmaShapeAll.lean#L42) gives

$$q_2^2 q_1^2\mid a_0-\tilde a_0.$$

Both cofactors are below $N^3$, so they agree. The first transition now determines $a_1$. It remains to bound the possibilities for each of the first three bases by 16.

## The determinant

Take a finite sample of such chains, and any four consecutive records. Regard each coordinate as a column on the sample. The column space $W$ has dimension at most three by row and column rank. Suppress the position index on the first record, and write $Y$ for the next entry. Then

$$Y=X+(q+1)(q+a).$$

In particular, $q,X,q(q+a)$ are in $W$, as is $a$. Suppose at least 17 distinct $q$ occur. Form any three-row determinant $D$ of the first three columns. For each sample, adjoin its row and the fourth column $a$. Expanding the vanishing determinant along that row gives $q\mid aD$, hence $q\mid D$. The [product of those primes](SigmaShapeAll.lean#L253) exceeds $N^{16}$. All entries of the three-column matrix are bounded by $N^5$, so $|D|\le6N^{15}\le N^{16}$. Thus $D=0$.

Dividing the rows by $q$ gives collinearity of the points $(q+a,qa)$. [There are three cases](SigmaShapeAll.lean#L385). Either $a$ is constant, $q+a$ is constant, or $(q-u)(a-u)=v$ with fixed rational $u,v$ and $v\ne0$. The two different residue classes prevent switching between the components of the degenerate hyperbola.

## Constant cofactor or constant sum

Write $a=c+dq$ with $c>1$ and $d=0$ or $-1$. The columns $1,q,X$ now span $W$ by interpolation. Every column is a polynomial in $q$ of degree at most three. The polynomial $P$ giving $Y$ satisfies

$$3P(t)-tP'(t)=(c+d+1)(t+1)^2+2c-d-1>0.$$

The factorization $P=BQ^2$ at the next record is a polynomial identity since both sides have degree at most nine and we have at least 17 distinct inputs. Here $B,Q$ represent the next cofactor and base. Any nonconstant $Q$ would have degree one and its root would be a common zero of $P,P'$. Hence [the next base is constant](SigmaShapeAll.lean#L561).

With a fixed base $y$, the following transition replaces an entry $Z$ by $(1+1/y+1/y^2)Z+y^2+y$. This [preserves the positivity test](SigmaShapeAll.lean#L629). Applying it twice more makes three successive bases constant. They determine $Y$ by the first argument, contradicting its nonconstant polynomial on the sample.

## Hyperbola

Put $s=t-u$ and $T=us+v$. Each record in the first position satisfies $as=T$ at $t=q$. After multiplying the columns $q,a,q(q+a)$ by $s$, the three numerators are

$$ts,\qquad T,\qquad t(ts+T).$$

[Their distinct degrees](SigmaShapeAll.lean#L957) give a basis, using $T(u)=v\ne0$. Write $Q/s,B/s$ for the next base and cofactor. The transition gives the polynomial identity

$$BQ^2=s^2\big(Tt^2+(t+1)(ts+T)\big).$$

Again interpolation suffices. The right side has degree at most five. Thus $Q$ has degree at most two. If its degree is at most one it is proportional to $T$. Otherwise $B$ has degree at most one and is a nonzero multiple of $T$. Evaluating at $u$ forces $Q(u)=0$, so $Q$ is proportional to $ts$. [The next prime](SigmaShapeAll.lean#L1020) would therefore be proportional to $a$ or $q$. Both columns vary, so a fixed rational ratio to a prime column forces equality. Equality with $a$ contradicts the residue classes. Equality with $q$ in the transition would imply $q\mid a$.

This proves the [bound of 16](SigmaShapeAll.lean#L1053) at the start of each four-record window, giving $16^3$ for six records.

## Scope and verification

The [linear cover](LINEAR.md) includes full records via the differences from zero, but its dimension bound can be much larger than three. The last hypothesis of [the reduction](https://github.com/lefttosolve2/open-math-agents/pull/285538) uses only the vector of signed differences. The estimate here leaves that hypothesis and the original termination problem open.

The single file imports Mathlib. Use [Mathlib for Lean 4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) or [Mathlib for Lean 4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

~~~sh
python3 check-shape.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/mathlib4
~~~

For a Lake dependency, add `--packages /path/to/project/.lake/packages`. The script uses an empty build directory, treats warnings as errors, compares [49 axiom reports](checks/SigmaShapeAll.axioms.txt) and runs leanchecker. The [4.33.1 log](checks/shape-4.33.1.log) and [4.34.1 log](checks/shape-4.34.1.log) record the same source digest.
