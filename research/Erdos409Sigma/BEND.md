# Gaps between quadratic bases in a quintic walk

Let $D(X)=X^2+X+1$. For primes $a_i,q_i>N\ge22$ with $a_iq_i^2\le N^5$ consider a sequence

$$a_{i+1}q_{i+1}^2+1=(a_i+1)D(q_i),\qquad a_i\equiv1\pmod4\quad(i<k).$$

Suppose there is a [quintic walk](SigmaBendPaper.lean#L1282) through these observations. Its charts are either cubic cofactor graphs $a=P(q)$ or quadratic base graphs $q=Q(a)$ over the rationals. The parameter changes are affine and the displayed transition holds identically.

* Let $0<i<j<k$ be successive quadratic base charts. Then **$j-i$ is odd and at least three**. Thus there are a positive even number of cubic cofactor charts in between.
* The leading coefficients $u,v$ of those quadratic charts satisfy $\nu_2(u)=\nu_2(v)\ge3$.

The [proof of the gap theorem](SigmaBendPaper.lean#L1447) uses no bounds on coefficient heights. It combines with the [logarithmic length bound for cubic stretches](HINGE.md). Bounding the number of reversals and proving [termination](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination) remain open.

## Leading and linear terms

All units below are at two. A reversal is a quadratic base chart with a cubic chart on either side. Two adjacent quadratic charts are impossible by the [growth bound](TURNING.md). On entry write the parameter as $mX+t$, on exit as $n(X-w)$. [Reduction modulo $D$ and the outgoing double root](SigmaBendPaper.lean#L540) give units $m,n$, even $u$, an odd linear coefficient of $Q$, and $4\mid t$.

Write $P(X)=LX^3+BX^2+CX+H$ for a neighboring cubic. Then $L/u^2$ is a unit and $B/u$ is even. These conditions and the [exceptional slope test](HINGE.md) force every slope between the reversals to be a unit. At each such step of slope $s$, $L=L's^5$ and $C\equiv C's^3\bmod 2u$. The [passage comparison](SigmaBendPaper.lean#L770) multiplies the slopes.

Let $T$ be the total slope from the first quadratic to the second. Then $u^2=v^2T^5$. With $b=Q_i'(w)$ and $V$ the linear coefficient of $Q_j$, comparing the linear terms shows that $(V^2T^3-b^2)/u$ is a unit. But $V^2T^3=(Vu/(vT))^2$, and [two unit squares differ by a multiple of eight](SigmaBendPaper.lean#L1019). This proves the valuation claim.

## Counting ordinary steps

Use the same scale $u$ throughout and put

$$\delta(P)=\frac{C-B^2/(4L)}{u}.$$

The coefficient $B/(2u)$ stays odd. For an ordinary change $s(X-r)$ the [exact difference](SigmaBendPaper.lean#L1086) is

$$s^3\delta(P')-\delta(P)=(3r+1)\frac{B}{2u}+(15r^2+6r+3)\frac{L}{4u}.$$

Since $r$ is even, this is odd. The error starts even on exit and ends odd on entry to the next reversal. Thus the number of [cubic-to-cubic steps](SigmaBendPaper.lean#L1254) is odd.

## Verification

After the [cubic check](HINGE.md#verification), run in the same shell

~~~sh
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/SigmaBendPaper.olean" SigmaBendPaper.lean
leanchecker --verbose SigmaBendPaper
~~~

Lean 4.33.1 and 4.34.1 passed with identical source, SHA-256 `1869290fb000feab50d16e99f976c6759c3d08b10fd16ff91ed34e6ce546aac2`. All seven printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.
