# Linear recurrences from matched prime coordinates

## An abstract two-sided theorem

Let $F$ be a subfield of a field $L$ of characteristic zero. Consider a [two-sided word](SigmaCorrespondencePath.lean) of pairs $(a_i,q_i)$ in $L$. Write $\Phi(T)=T^2+T+1$. At each position require the following conditions.

* $q_i\ne0$ and $a_{i+1}q_{i+1}^2+1=(a_i+1)\Phi(q_i)$.
* With $(a,q,r,z)=(a_i,q_i,q_{i+1},q_{i+2})$, the element $r$ is algebraic over $F(a,q)$. There are $F$-derivations $D,E$ on $L$ dual to $a,q$, and some $s\in F^\times$, such that $\Phi(q)Er-(a+1)(2q+1)Dr=srz$.
* Some subring of $L$ contains $F$ and all coordinates but contains no $f(q_i)/q_{i+1}$ with $0\ne f\in F[T]$. The subring may vary with the position.

Suppose arbitrarily long blocks strictly to the left of zero span $F$-spaces of bounded dimension. For each fixed length suppose the blocks have only finitely many types up to matching all coordinates by a field isomorphism fixing $F$ between subfields of $L$. [SigmaCorrespondence.types](SigmaCorrespondenceCoding.lean) proves the latter hypothesis from finite equation and prediction lists over an intermediate field $K$ with $(a_i,q_i)$ algebraically independent over $K$. At every $i$, some nonzero equation in the first three coordinates $a_i,q_i,q_{i+1}$ must hold, and one rational rule in those coordinates must give $q_{i+2}$.

[**Structured.forward and Structured.extend**](SigmaCorrespondenceDeterminism.lean) give two conclusions.

1. One positive-order homogeneous linear recurrence over $F$ works on both sequences at all shifts $i\ge0$.
2. Any such recurrence holding at all shifts $i<0$ holds also at shift zero. There is no bound on its prescribed order here.

## Reason for propagation

Take a sufficiently long interval of minimal recurring rank. Each long enough subblock spans the same space $W$. Two subblocks match with a lag of at least two, and the [matching graph preserves $W$](SigmaCorrespondenceStable.lean).

By [implicit differentiation](SigmaCorrespondenceImplicit.lean), after two adjacent pairs match, the next base matches up to a scalar $t\in F^\times$. Its cofactor then matches up to $1/t^2$, and the following base again matches up to a scalar. Write $z,w$ for the two target bases. The lag ensures the source cofactor at the last step already has an image in $W$. Eliminating the cofactor at $z$ gives [a divisibility in the chosen subring](SigmaCorrespondenceResidual.lean) at $w$. In detail the ring contains $f(z)/w$ for
$$
f(T)=(1+(t^2-1)\Phi(T))\Phi(tT)-t^2\Phi(T).
$$
Hence $f=0$. Since $f(-1)=t^3(t-1)$, the scale $t$ equals one. [Induction](SigmaCorrespondenceSeed.lean) now continues the matches forward forever.

A linear dependence between consecutive vectors of pairs, each vector covering one full period of the shift, then works at every nonnegative shift. Applying the same graph to a prescribed relation one lag before zero proves the second conclusion.

## A separate finite bound over the rationals

[**SigmaRecurrence.logarithmic**](SigmaRecurrenceLogarithmic.lean) gives a bound of $C_r(1+\lfloor\log_2 B\rfloor)$ for the number of transitions under rational recurrences of fixed order $r$. The coordinates must be primes larger than $C_r$ through the last position and bounded by $B$ through the next $r-1$ positions. A [standalone version](https://github.com/SeokhunEom/open-math-agents/blob/6fa905b3cf80bcf7ef5bf012a5f26c70a854162f/research/Erdos409Recurrence/README.md) includes the proof using only Mathlib.

The abstract hypotheses above still have to be established in any arithmetic application. Neither theorem proves termination of the divisor-sum iteration.
