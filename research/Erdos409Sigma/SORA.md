# An algebraic obstruction for the two-square condition

For coprime integers $q,r>1$, put
$$
D(q,r)=(q+1)r^2+(q^2+q+1)(r+1).
$$
Suppose every prime dividing $D(q,r)$ divides $q^2r^2-1$. Such pairs arise from the [long constant runs](SPOKE.md) in [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

[**SigmaSora.separated**](SigmaSoraAll.lean#L393) reduces the following assertion to a one-variable prime support theorem. Fix any rational function $B/A$ over $\mathbb Q$ with $A\ne0$. There is a positive $\varepsilon$ such that for all sufficiently large $q$ we have
$$
  |B(q)/A(q)-r|\ge \varepsilon .
$$
The sole input [Escape](SigmaSoraAll.lean#L200) says that an integer polynomial irreducible over $\mathbb Q$ of degree at least two cannot take nonzero values at arbitrarily large positive integer arguments with prime factors drawn from a fixed finite set. This file treats it as a hypothesis. An unconditional algebraic result is [SigmaTeal.graph](SigmaTealAll.lean#L720).

## From prime support to polynomial divisibility

Divide $B$ by $A$. The remainder divided by $A$ tends to zero. The polynomial quotient evaluated on integers lies in a fixed rational lattice, so it suffices to exclude equality with $r$ for that quotient. Write it as $P/k$ with $P\in\mathbb Z[X]$ and minimal positive integer denominator $k$. Suppose $P(q)=kr$ for unboundedly many $q$.

Write $T=X+1$, $U=X^2+X+1$, and
$$
 G=T P^2+U k(P+k),\qquad E=X^2P^2-k^2.
$$
Then $G(q)=k^2 D(q,r)$. At every prime of $D$ we have [both](SigmaSoraAll.lean#L290) $r=q^3$ and $q^8=1$ in the residue field. Hence every prime of $G(q)$ away from $k$ divides both $q^8-1$ and $E(q)$.

Every [rational root](SigmaSoraAll.lean#L161) of $G$ is $-1$ and satisfies $P(-1)=-k$, by [the descent](DIPPER.md). For a nonlinear irreducible factor coprime to one of $X^8-1,E$, Bézout gives a fixed integer divisible by every prime of the factor value away from $k$. Escape gives a contradiction. [Factoring the primitive part](SigmaSoraAll.lean#L208) shows that $G$ divides a power of $X^8-1$ and a power of $E$ over the rationals.

## A binary polynomial identity

Suppose $\deg P=b\ge2$. Since $G$ divides a power of a monic polynomial with unit constant term, its leading coefficient divides every coefficient and its constant term divides its leading coefficient. A prime dividing every coefficient must be $3$. Indeed, it cannot divide $k$ by minimality, and [reducing the identity](SigmaTealAll.lean#L273) gives $P+k=(X+1)L$ and $P^2=-UkL$. Thus $L\mid k^2$, and evaluation at $-1$ and $0$ gives $3k^2=0$ in the residue field. The constant term cannot be divisible by $9$ if $3\nmid k$. The leading coefficient is a nonzero square, hence equals one. Now $P(0)^2+k(P(0)+k)=1$, so $k=1$ and $P(0)\in\{0,-1\}$.

In characteristic two, $X^8-1=T^8$, so
$$
 T P^2+U(P+1)=T^{2b+1}.
$$
Since $U$ is squarefree and coprime to $T$, [there is an $L$](SigmaTealAll.lean#L104) with
$$
 P+T^b=U L,\qquad P+1=T U L^2,\qquad b=3+2\deg L .
$$
Apply $1+T\,d/dX$ to $T^b+1=U(TL^2+L)$. As $b$ is odd and $U'=1$, this gives
$$
 T^2L^2=U L-T L-T U L'-1 .
$$
The degrees imply $L$ is constant and therefore $L=1$. This proves [**$P=X^3$ over $\mathbb F_2$**](SigmaTealAll.lean#L191). In particular $P(0)=0$ over the integers. Then $q$ divides $r$, contradicting coprimality.

In degree one with positive slope the same content calculation forces $k=2$ and $P=X-1$. The [second divisibility fails at $X=i$](SigmaTealAll.lean#L654). A decreasing line cannot give unbounded positive arguments, and a constant $r>1$ makes the constant term too large.

## Verification

The three modules compile and pass independent kernel replay with Mathlib alone on Lean 4.33.1 and 4.34.1. All 112 axiom reports match across versions. To reproduce, run

~~~sh
python3 check-sora.py --lean /path/to/lean --mathlib /path/to/built/mathlib
~~~

This part of the proof only establishes the stated implication from Escape. It leaves the general two-square support problem and termination open.
