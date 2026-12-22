# Excluding cubic parametrisations of the two-square condition

Let $q,r>1$ be coprime integers with
$$
 \operatorname{rad}\Delta(q,r)\mid q^2r^2-1,\qquad
 \Delta(q,r)=(q+1)r^2+(q^2+q+1)(r+1).
$$
Let $P,R\in\mathbb Q[T]$ have degrees $m\le n$. Suppose that $q=P(t),r=R(t)$ for rational parameters $t$ giving arbitrarily large $q+r$.

[**SigmaDove.forced**](SigmaDoveParam.lean#L24) proves
$$
 m\ge4,\qquad n\ge7,\qquad 4\mid m+n,\qquad m=4\ \Longrightarrow\ n=12.
$$
The [previous bounds](GODWIT.md) $m+2\le n\le3m$, $n\ne2m$ and the leading coefficient and discrepancy conditions remain in force. The [uniform separation result](SigmaDoveParam.lean#L15) takes $R$ to be the polynomial quotient of $B$ by $A\ne0$. If the combined conditions fail, there is a positive lower bound for $|B(t)/A(t)-r|$ at all sufficiently large pairs with $q=P(t)$.

For a putative [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) counterexample, [the orbit application](SigmaDoveParam.lean#L43) concerns blocks in which the product of the exact prime powers with exponent at least two remains $q^2r^2$ for at least $2\Delta(q,r)$ steps, where $q,r$ are distinct primes. Finiteness of all pairs and termination both remain open.

## The two exponents

Use $A=X+1$, $U=X^2+X+1$, $Y^2+UY+AU=0$, and the functions $H,L,M$ of [the projection argument](GODWIT.md#the-implicit-equation). That argument gives $m+n=2(j+k)$, $2j\ge m$ and a formula for $N(H)$. The [vanishing of the determinant](SigmaDoveStructure.lean#L222) now gives the full identity $H^2=c L^jM^k$ with $c\ne0$.

If $j+k$ were odd, then $L^{j+1}M^k$ would be a square by $LM=(Y-AX^3)^2$. This would make $L$ a square in the function field over $\mathbb C$. For $h^2=L$ we have $N(h)=\pm A^2(X^2+1)$. Consequently
$$
 \operatorname{Tr}(h)^2=\operatorname{Tr}(L)+2N(h)
 \in\{X^2-3X-3,\ (2X+1)^2 U\}.
$$
Each possibility has a simple zero. [The formal proof](SigmaDoveStructure.lean#L77) clears denominators first. Hence $4\mid m+n$.

## A cubic fibre

If $m=3$ the previous bounds leave $n=5,9$. Write
$$
 P=\alpha(Z^3+p Z)+e,\qquad Z=T-d,\qquad q_0=(X-e)/\alpha.
$$
Set $T_0=0$ when $n=5$ and $T_0=X^3$ when $n=9$. On $P=X$, reduce $R-T_0(P)$ to $uZ^2+vZ+w$. In the first case $u,v,w$ have degree at most one in $X$, in the second at most two since the leading coefficients of $R$ and $P^3$ agree. Write $K(S)=S^3+B S^2+C S+D$ for the monic polynomial with these three values as roots, retaining multiplicities. Its [discriminant](SigmaDoveStructure.lean#L449) is
$$
 (-4p^3-27q_0^2)(v^3+p u^2v-q_0 u^3)^2 .
$$
Call a polynomial *thin* here if it is a polynomial of degree at most two times a square. This property [survives cancellation of square factors](SigmaDoveStructure.lean#L1017).

Put $z=Y-AT_0$. Then $-A^3 K(z/A)$ is [the restriction of the resultant](SigmaDoveStructure.lean#L735) after dividing by $\alpha^n$. The value at $(-1,-1)$ is one, which [fixes the scalar and the sign](SigmaDoveStructure.lean#L408). For $n=5$ the possibilities for $(j,k)$ are $(2,2),(3,1),(4,0)$. Thus $-A^3 K(z/A)$ is $(AX^3-Y)^2$, $L(AX^3-Y)$ or $L^2$. For $n=9$ we have $j=k=3$, giving $(AX^3-Y)^3$.

Any two triples $(B,C,D)$ giving the same restriction [differ by](SigmaDoveStructure.lean#L849)
$$
 E\,(A,2AT_0+U,AT_0^2+U(T_0+1)).
$$
For $n=5$, $E$ is constant and we get [three discriminant tests](SigmaDoveStructure.lean#L1068). For $n=9$ we start from $(0,0,0)$ and $\deg E\le 1$. Here $E=0$ would imply [the forbidden identity](SigmaDoveStructure.lean#L1149) $R=P^3$. Put $\Psi=AX^6+U(X^3+1)$, $\beta=2AX^3+U$ and
$$
 Z_1=18A\beta\Psi-4\beta^3,\qquad Z_2=A^2\beta^2-4A^3\Psi .
$$
After dividing by $E^2$, the [fourth test](SigmaDoveStructure.lean#L1065) asks whether $-27\Psi^2+E Z_1+E^2 Z_2$ is thin.

## Reduction at eleven

Clear the parameter denominator homogeneously, writing $E=G/d$ with $G\in\mathbb Z[X]$ and the least positive integer $d$. If a nonzero integral polynomial is thin over $\mathbb Q$, [Gauss's lemma](SigmaDoveFinite.lean#L28) gives a factorisation $F=QW^2$ over the integers with $\deg Q\le2$ and $W$ primitive. In particular its reduction is thin. Any nonzero reduction of degree $s$ would have a common divisor with its derivative of degree at least $(s-2)/2$.

* If $11\mid d$, the homogeneous form reduces to a nonzero square times $U(U-4A)$. This [quartic](SigmaDoveFinite.lean#L453) fails the test.
* Otherwise divide by the appropriate power of $d$. For the [33 degree-five cases](SigmaDoveFinite.lean#L488) and the [120 nonzero degree-nine cases](SigmaDoveFinite.lean#L734), explicit polynomial combinations of the reduction and its derivative have degree below the required bound and are nonzero. Each coefficient calculation is [verified in Lean](SigmaDoveFinite.lean#L237).
* For the degree-nine test with $G\equiv0\pmod {11}$, write $G=cV$ with $V$ primitive and $c\ne0$. Set $T=dVZ_1+cV^2Z_2$, so $F=-27d^2\Psi^2+cT$. We have $W\mid 2\Psi'F-\Psi F'=c(2\Psi'T-\Psi T')$. Primitivity allows cancelling $c$ before reduction. Modulo eleven, $W$ divides $\Psi$ by the square factorisation and the fact that $\Psi$ has simple roots. Hence $W\mid 2\Psi'dVZ_1$. A [fixed Bézout identity](SigmaDoveFinite.lean#L463) gives $\gcd(\Psi,2\Psi' Z_1)=1$, so $W\mid V$. This is [impossible](SigmaDoveAll.lean#L281) since $\deg W\ge6$ and the nonzero reduction of $V$ has degree at most one.

## Reproduction

Use the [pinned dependencies](README.md#reproduction).

~~~sh
python3 check-dove-core.py --lean /path/to/lean-4.33.1/bin/lean --mathlib /path/to/mathlib4
python3 check-dove.py --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The [Lean 4.33.1 core run](checks/dove-core-4.33.1.log) matched 583 axiom reports across nine application modules and passed independent kernel replay. The [Lean 4.34.1 run](checks/dove.log) checked source hashes, rebuilt and replayed all 916 OpenAI Math modules, and matched 781 axiom reports across 15 independently replayed application modules. Both runs completed locally.
