# Two bases separated by an unknown row

Put $\Phi(r)=r^2+r+1$. A run consists of primes $Q_i,A_i>N$ with $X_i=A_iQ_i^2\le N^5$ and $X_{i+1}+1=(A_i+1)\Phi(Q_i)$. Each run below has at least four transitions. All the conclusions hold for sufficiently large $N$.

## Results

* Prescribe $Q_0=q$ and $Q_2=z$ with $\gcd(z,\Phi(q))=1$. There is a [common set](SigmaSeparatedAll.lean#L263) of at most $N^{95/96}$ possible starting pairs $(Q_0,A_0)$ over **all** such runs. No restriction is placed on $Q_1$ beyond the run conditions.
* A [list of up to $N^{1/192}$ pairs](SigmaSeparatedAll.lean#L299) costs at most $N^{191/192}$ starts in total under the same coprimality condition. When $Q_{i+2}\equiv2\bmod3$, a [single signed list](SigmaSeparatedAll.lean#L323) of that size covers $(Q_{i+1}-Q_i,A_{i+1}-A_i)$ wherever $(Q_i,Q_{i+2})$ belongs to the prescribed list and four transitions remain.

A proof of the fixed-length hitting statement would still need to handle runs that miss the list. The termination problem remains open.

## Two divisors at one middle row

Write $(q,a),(r,b),(z,c)$ for the first three pairs and take $U=\Phi(q)$, $V=z^2$. At the middle pair,

$$U\mid br^2+1,\qquad V\mid (b+1)\Phi(r)-1,\qquad UV\ge N^4.$$

[The next base differs from the preceding cofactor](SigmaReturnsAll.lean#L547), so $z\ne b$. The second divisibility gives $z\nmid\Phi(r)$. Thus $V$ is coprime to $b\Phi(r)$. The [curve cover](SigmaSkipCurveAll.lean#L412) below works for arbitrary coprime positive $U,V$ satisfying the displayed size bound, and arbitrary positive $b$ with $N<r$ and $br^2\le N^5$, assuming these two divisibilities and this last unit condition.

For any fixed positive integer $t$, the cover uses at most $N^{1/t}$ nonzero integer plane equations of bounded degree in each variable. The degree bound and threshold depend only on $t$.

## Proof of the cover

In the [triangular rank estimate](SigmaSplitModuliAll.lean#L550), use two possible functions for an input $b$ with an earlier input $r$. The logarithmic derivatives with respect to $b$ are

$$\frac{br^2}{br^2+1},\qquad\frac{b\Phi(r)}{(b+1)\Phi(r)-1}.$$

At finite places dividing $U$ use the first fraction. At those dividing $V$ use the second. The numerators are units there and the supports are disjoint. The [gain](SigmaSplitModuliAll.lean#L283) includes the full multiplicities of both divisors at every sample, with their common cost paid once across the samples. At infinity a later coordinate can be replaced by its positive difference from an earlier one. The resulting polynomial law is uniform in the divisors.

Choose $k=24t$ and $B=\lfloor N^{1/(4t)}\rfloor+1$. Group the samples using the label

$$\min\left(B^2,\left\lfloor\frac{Br}{N+1}\right\rfloor\right).$$

Whenever $r_j>r_0$ have the same label, [the width estimate](SigmaSkipCurveAll.lean#L214) gives $B(r_j-r_0)b_j\le UV$. For $r_j\ge BN$ this already follows from $b_jr_j^2\le N^5$. For smaller $r_j$ use the bin width and $b_j\le N^3$.

Take $k+1$ samples with the same label, the first base strictly smaller than all the others. Order the base variables before the cofactor variables. Charge the product of the inputs times $NUV$, using moduli $1,1$ for the bases. After cancellation the [margin needed for the polynomial law](SigmaSkipCurveAll.lean#L150) is

$$N^2r_0b_0\prod_{j=1}^k(r_j-r_0)b_j\le(UV)^k.$$

This holds since $N^2r_0b_0\le N^6\le B^k$. The [ordered grid argument](SigmaSkipCurveAll.lean#L359) converts the law to at most three plane equations per label. It allows several cofactors for a single base. For large $N$, $3(B^2+1)\le N^{1/t}$.

## Recovering the start

Use $t=192$ and apply the [three-transition path classification](SigmaRigidPathsAll.lean#L1044) at the middle pair. Its three alternatives are handled in [combine](SigmaSeparatedAll.lean#L170).

1. A list of possible middle pairs has size at most $N^{47/48}$. Each $r$ determines at most one $a$. Indeed $b$ is fixed modulo $z^2$, and then $a$ is fixed modulo $r^2z^2$ by the two transitions and coprimality. The interval $a\le N^3$ is shorter than this modulus.
2. The minimum of $r,b$ belongs to a small exceptional list. For fixed $r$ use the same recovery. For fixed $b$ use the [two-prime estimate](MINLINK.md) for given $q,b$.
3. There are at most $N^{1/48}$ polynomial paths. On each realized path the base one step later is [nonconstant of degree at most two](SigmaSeparatedAll.lean#L94). Its prescribed value $z$ leaves at most two parameters and hence at most two middle bases.

The combined cost fits $N^{95/96}$. Taking the union over the prescribed pairs and using uniqueness of a prime pair for the successor gives the signed list.

## Verification

[Full kernel replay](checks/replay-separated.log) covers 916 OAI modules and 89 applications on Lean 4.34.1. See the [reproduction instructions](README.md#reproduction).
