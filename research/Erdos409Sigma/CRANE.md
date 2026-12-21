# A strict degree ratio below four

Take coprime $q,r>1$ with
$$
 \Delta(q,r)=(q+1)r^2+(q^2+q+1)(r+1),\qquad
 \operatorname{rad}\Delta(q,r)\mid q^2r^2-1 .
$$
If fixed $P,R\in\mathbb Q[T]$ take the values $q,r$ at common rational parameters for arbitrarily large $q+r$, then
$$
 \deg R<4\deg P,\qquad \deg P<4\deg R.
$$
This sharpens [the factor ten](WHIMBREL.md) and retains all the [degree, parity and leading coefficient conditions](AVOCET.md). See [**SigmaCrane.forced**](SigmaCraneParam.lean#L24). If $A,B$ are fixed polynomials over $\mathbb Q$, $A\ne0$, and $P$ and the polynomial quotient of $B$ by $A$ fail the combined test, [**SigmaCrane.both**](SigmaCraneParam.lean#L14) bounds $|B(t)/A(t)-r|$ below by a positive constant for $P(t)=q$ and $q+r$ sufficiently large.

In a counterexample to [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2), the [orbit version](SigmaCraneParam.lean#L40) applies whenever the product of the full prime powers of exponent at least two equals $q^2r^2$ for at least $2\Delta(q,r)$ consecutive terms, with $q,r$ distinct primes. This is a constraint on fixed parametrizations. It leaves open the finiteness of all such pairs.

## Weighted logarithmic derivative

For $F,Q,T\in\mathbb C[X]$ with $F$ nonconstant, $F\mid QF'-T$ and $\deg T<\deg F$, suppose $\Re Q(z)>0$ at every root of $F$. Then
$$
 \deg T=\deg F-1,\qquad \Re\frac{\operatorname{lc} T}{\operatorname{lc} F}>0.
$$
Indeed, the coefficient at degree $\deg F-1$ divided by the leading coefficient of $F$ is the sum of $Q(z)$ over the roots of $F$ with multiplicities. The [formal proof](SigmaCraneAll.lean#L99) keeps track of positivity by removing one linear factor at a time.

By the [arithmetic reduction](AVOCET.md) we may sample at positive integers and assume positive leading coefficients. At every complex root of $\Delta(P,R)$, the values $x=P(z)$ and $y=R(z)$ satisfy $x^8=1$, $x\ne1$, $y=x^3$. Put
$$
 U=P^2+P+1,\quad Y=2(P+1)R+U,\quad Z=U(U-4(P+1)),\quad
 F=Y^2-Z=4(P+1)\Delta(P,R).
$$
The useful weight is $Q=(1-P)Y$. At a root of $P+1$ its value is 2. At any other root of $F$,
$$
 Q(z)=1+x^3-2x^5,\qquad \Re Q(z)=1-\Re x^3>0,
$$
because $x^5=\overline{x^3}$ and $x^3\ne1$. These are the [positivity checks](SigmaCraneAll.lean#L144).

Write $m=\deg P$, $n=\deg R$. If $n\ge4m>0$, take
$$
 T=(1-P)(2Y'Z-YZ').
$$
Then $QF'-T=2(1-P)Y'F$. The degrees of $Y,Z$ are $m+n,4m$, so
$$
 \deg T=6m+n-1\le2m+2n-1=\deg F-1 .
$$
The coefficient ratio has negative sign since $2\deg Y-\deg Z>0$ and $1-P$ has negative leading coefficient. This contradicts the weighted logarithmic derivative, even at equality. The [complex polynomial theorem](SigmaCraneAll.lean#L318) and its proof use only Mathlib and the earlier polynomial calculations. The [integral application](SigmaCraneAll.lean#L400) uses the prime support theorem through the escape hypothesis, discharged in [SigmaEider](EIDER.md).

## Verification

Use the [pinned dependencies](README.md#reproduction).

~~~sh
python3 check-crane-core.py --lean /path/to/lean-4.33.1/bin/lean --mathlib /path/to/mathlib4
python3 check-crane.py --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The [Lean 4.33.1 core](checks/crane-core-4.33.1.log) passed for six modules and 248 axiom reports. The [full Lean 4.34.1 run](checks/crane.log) replayed all 916 OpenAI Math modules followed by 13 application modules and 449 application axiom reports. Both runs started in empty build directories.
