# Polynomial parametrizations of the two-square support condition

Take coprime integers $q,r>1$ such that
$$
 D(q,r)=(q+1)r^2+(q^2+q+1)(r+1),\qquad
 \operatorname{rad} D(q,r)\mid q^2r^2-1 .
$$
These include the pairs of distinct primes occurring in the [long constant runs](SPOKE.md) for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). There is already a [single algebraic curve](AXLE.md) containing all these pairs. Which polynomial parametrizations could carry infinitely many of them?

## Result

Let $P,R\in\mathbb Q[T]$ be fixed. Write $m=\deg P$, $n=\deg R$ and $\alpha,\beta$ for their leading coefficients. Call the pair admissible here when
$$
 m,n\ge2,\qquad |m-n|\ge2,\qquad m\equiv n\pmod2,\qquad
 |\alpha|^n=|\beta|^m.
$$
By [**SigmaAvocet.forced**](SigmaAvocetOrbit.lean#L23), if there are pairs with $q+r$ arbitrarily large and $q=P(t)$, $r=R(t)$ for some $t\in\mathbb Q$, then the two polynomials must be admissible. In particular no pair of equal degrees, or of opposite parity, works. This holds without a bound on the denominator of the parameter.

There is a uniform [**separation result**](SigmaAvocetOrbit.lean#L14). Fix $P,A,B\in\mathbb Q[T]$ with $A\ne0$ and let $R$ be the polynomial quotient of $B$ by $A$. If $P,R$ fail any of the four conditions, there are $\varepsilon>0,N$ such that for every pair as above with $q+r\ge N$, and every rational $t$ with $P(t)=q$,
$$
 \left|\frac{B(t)}{A(t)}-r\right|\ge\varepsilon .
$$
One can enlarge $N$ to avoid the finitely many rational zeros of $A$. For example, this rules out approaching a cubic polynomial in $t$ when $q=t^2+1$. The case $P(T)=T$ recovers [the rational-function obstruction](EIDER.md).

[**SigmaAvocet.direct**](SigmaAvocetOrbit.lean#L39) gives the same gap in a hypothetical counterexample to R2.H2, whenever the product of the exact prime powers of exponent at least two is $q^2r^2$ for at least $2D(q,r)$ consecutive positions, with $q,r$ distinct primes. The constants work across all starting values and positions. These are necessary conditions. Finiteness for all coprime pairs and termination are open.

## Proof

1. **Arithmetic input.** If $P$ is nonconstant, [all rational arguments giving integers](SigmaAvocetAll.lean#L579) lie in one fixed lattice. This follows from the rational root theorem applied to a fixed integral multiple of $P-q$. On each half of the lattice, reparametrize by nonnegative integers. Reparametrization scales the leading coefficients in a way that preserves the stated test. Both sampled polynomials have positive leading coefficients if their values tend to infinity. Constant and linear cases follow from the earlier fibre and graph bounds.
2. **All complex roots.** Write $F=D(P,R)$. At primes of the sampled value of $F$, away from fixed denominators, we have $P^8=R^8=1$ in the residue field. [Clearing denominators and applying the earlier capture lemma](SigmaAvocetAll.lean#L494) gives polynomial divisibility of powers of $P^8-1,R^8-1$ by $F$. Here [the rational zeros](DIPPER.md) cover degree one factors and [the prime support lemma](EIDER.md) covers higher degrees. At any complex root of $F$ the values $x=P$, $y=R$ are therefore eighth roots of unity. Taking conjugates in $(x^2+x+1)(y^2+y+1)=x^2y^2$ gives the same left side equal to one. Thus [$x\ne1$ and $y=x^3$](SigmaAvocetAll.lean#L797).
3. **Two norm computations.** Put $J=P+R-1$, $U=1+J(P+1)$, $V=1+J(R+1)$. Then
   $$
    UV=1+FJ,\qquad F=3+J((P+1)(R+1)+1).
   $$
   Write $[H,G]$ for the product of $G$ at the complex roots of $H$, counted with multiplicity. This is a rational number by the resultant formula. In particular $|[F,U]|=1$ because it and its reciprocal are products of algebraic integers. Similarly $3^{\deg F}/|[F,J]|$ is integral. Interchanging the two polynomials in a resultant gives [the identities](SigmaAvocetAll.lean#L239)
   $$
    |L_F L_J|^{\deg U}=|L_U|^{\deg F+\deg J},\qquad
    |[F,J]|\,|L_F|^{\deg J}=3^{\deg J}|L_J|^{\deg F}
   $$
   with $L$ denoting leading coefficient. For $m=n>0$ the first forces $\alpha=\beta$ and the second gives $|[F,J]|=12^n$. But $12^n$ cannot divide $27^n$. For $m<n$ we get $\alpha^n=\beta^m$ and $|[F,J]|=3^n$.
4. **Parity.** At a root of $F$, according as $x=-1$, $x^2=-1$, or $x^4=-1$, the squared absolute value of $J$ is $9,1,3$ respectively. [Each irreducible factor](SigmaAvocetAll.lean#L852) has a single type. The last two types have degrees divisible by two and four respectively by the cyclotomic field degree. Writing the three total degrees as $a,2b,4c$ gives $m+2n=a+2b+4c$ and $2n=2a+4c$ by the second norm computation. Hence $m,n$ have the same parity.
5. **Approximation.** For large arguments the polynomial quotient and the rational function differ by a term tending to zero. The quotient values lie in a fixed rational lattice. The exact obstruction therefore gives [a positive uniform gap](SigmaAvocetAll.lean#L1235).

## Reproduction

The Mathlib-only file [SigmaAvocetAll.lean](SigmaAvocetAll.lean) takes SigmaSora.Escape as an input to the arithmetic step. The [application](SigmaAvocetOrbit.lean) discharges it via SigmaEider.escape, using the [pinned OpenAI Math sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).

~~~sh
python3 check-avocet-core.py --lean /path/to/lean-4.33.1/bin/lean --mathlib /path/to/mathlib4
python3 check-avocet.py --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The [core replay](checks/avocet-core-4.33.1.log) covers four modules and 198 axiom reports. The [full replay](checks/avocet.log) covers all 916 OpenAI Math modules followed by ten application modules and 396 application axiom reports. Both scripts build in fresh directories.
