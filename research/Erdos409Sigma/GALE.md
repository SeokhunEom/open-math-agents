# Polynomial recovery from one integer at the fifth-power boundary

Consider the [sampled runs](SAIL.md) for the divisor-sum iteration in [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). The following conditional result uses no additional label. The [unconditional linear basis theorem](WAVE.md) has different hypotheses and allows a label.

## Statement

Use the rational ultrapower along the sampling ultrafilter $u$, with level $M\to\infty$. Write $F$ for the [field](SigmaTablesConstants.lean) of rational germs of logarithmic height $O(\log M)$ which, for each $\epsilon>0$, lie along $u$ on lists of size at most $M^\epsilon$ depending only on the level. Write $E$ for the relative algebraic closure of $F(T)$ in the ultrapower.

Take a sampled start $p$ and any shift $m$ with $H-m\to\infty$. Suppose there is a positive integer sequence $T\le M^{1+o(1)}$ such that
$$
x_{p+m}\in E .
$$
Then **every divisor of every fixed later term is a polynomial in $T$ of degree at most eight over $F$**. More precisely, for each fixed $j\ge 0$ and each sequence $d$ dividing $x_{p+m+j}$ along $u$, there exists $f\in F[X]$ of degree at most eight with $f(T)=d$ in the ultrapower. See [SigmaGale.window](SigmaGaleWindow.lean). In particular at $m=0$ one can take **any** of the three initial prime factors for which the algebraic dependence holds, by [SigmaGale.start](SigmaGaleStart.lean).

The statement does not establish the existence of $T$, a simultaneous description at shifts $j$ growing with the sample, or termination.

## Proof

The starting value avoids every family of lists of size at most $M^{1-\delta}$ for a fixed $\delta>0$. Call this property **broadness**. An [algebraic dependence](SigmaGaleDecode.lean) on $T$ allows us to read the starting value from subpower lists given $(M,T)$. Taking the union over each list of candidate parameters shows that [$T$ is itself broad](SigmaGaleBroad.lean). In particular it is [transcendental](SigmaDuneSeed.lean) over $F$.

### Recovering a transition

For any [permitted transition](SigmaSailShapes.lean) with input in $E$, [SigmaGale.process](SigmaGaleProcess.lean) puts the input prime factors and the next term in $E$. There are two ingredients.

1. For $0<Q<M^6$ and an intermediate field $K\subseteq E$, any positive [logarithmic derivative gain](SigmaReefCredit.lean) over $K$ forces [$Q\in E$](SigmaDuneCapture.lean). If $Q$ were outside $E$, the pair $(T,Q)$ would be algebraically independent over the table field. On a common congruence class use a quotient $w=(b+T+sQ)/L$ with the [choice of modulus](SigmaDuneBand.lean) arranged to control the loss at its prime divisors. For each selected function $f$ compare the coordinates $(T,f)$ with the fallback $(w,Q)$. The [local estimates](SigmaDuneChoice.lean) retain a [positive gain](SigmaDuneOffer.lean) per copy. Arbitrarily many independent copies contradict the [Jacobian bound](SigmaDuneLimit.lean). Applying this test to prime pairs, fourth powers and triples leaves [one possibility](SigmaDuneRow.lean). The input is $a(qr)^2$, all three primes are outside $E$, and $r$ is transcendental over $E(q)$.
2. In that possibility, express the input as $f(T)$ by the derivative argument below. Write $f=D^2G$ with $G$ squarefree. Because $q,r$ are distinct primes larger than $M$ and avoid subpower lists, [both divide $D(T)$ locally](SigmaGaleRepeated.lean). Indeed a squared prime divides the value to order at least two, so the derivative vanishes modulo that prime. If $D(T)$ were a unit, $G$ and $G'$ would then have a common zero after reduction, impossible by [Bézout](SigmaGaleTable.lean). The quotient $D(T)/(qr)$ has [listed denominators](SigmaGaleDivide.lean). Its square times $G(T)$ equals the prime $a$. Clearing denominators forces the quotient's numerator to divide a product of listed denominators. [Divisor lists](SigmaGaleRigidity.lean) then put the quotient in $F$, so [$a\in E$](SigmaGaleCapture.lean), a contradiction.

### Differentiation

Let $P$ be [a derivation](SigmaGaleAxis.lean) fixing $F$ with $PT=1$. For $Y\in E$ whose denominator is $M^{o(1)}$, the nonzero derivative $PY$ also has subpower denominator and
$$
h(PY)+\log M\le h(Y)+o(\log M)
$$
for rational logarithmic height $h$. This is [SigmaGale.Axis.drop](SigmaGaleDrop.lean).

To see the mechanism, use consecutive moduli $\lfloor M^{k/(k+1)}\rfloor+1$ and $\lfloor M^{k/(k+1)}\rfloor+2$ for arbitrarily large fixed $k$. Broadness gives [arbitrarily large fibers](SigmaGaleFibers.lean) at fixed level, residue and subpower label. Compare $Y$ with $\lfloor T/L\rfloor+1$ for each modulus $L$. The [Jacobian estimate](SigmaGaleBarrier.lean) bounds the gain using $L\,PY$. Coprimality of the two moduli controls the denominator of $PY$. The same estimate shows that whenever $Y$ is a positive integer divisible by $q^2$ for a prime $q\ge M$, [$PY$ vanishes at $q$](SigmaGaleSquare.lean).

As $P$ preserves $E$ and its constants in $E$ are exactly $F$, induction by [taking polynomial primitives](SigmaGalePolynomial.lean) gives degree at most $k$ whenever $h(Y)\le(k+o(1))\log M$. Finally [iterate the transition](SigmaGaleRun.lean). Each divisor is a positive integer at most $M^8$ and hence has the required [height bound](SigmaGaleSize.lean).

## Verification

Use the [replay instructions](README.md#reproduction) with `--target SigmaGaleStart`. The dependency closure has 2,475 application modules and 916 pinned OpenAI Math modules. The [check record](checks/gale.log) covers the 92 additions in Lean 4.34.1.
