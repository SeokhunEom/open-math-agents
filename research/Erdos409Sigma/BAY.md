# Excluding all one-parameter descriptions at height one

For the divisor-sum iteration in [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2), the hypothesis of [polynomial recovery](GALE.md) **cannot hold at the sampled starting points** of a putative counterexample at the fifth-power boundary. The argument uses [integral trajectories](FOAM.md) and a finite obstruction to affine returns.

## Statement

Let $x$ be a strictly increasing [chain](SAIL.md) with no squarefree term. Take any [sample](SigmaSailSample.lean) of runs, with starting positions $p_i$, levels $M_i=H_i^{K_i}$ and ultrafilter $u$. Thus $H,K\to\infty$ and the starts have full density in the sense of [SigmaDense](SigmaDenseAll.lean). In particular, a sample exists if $x_j^d\le j^{5d+1}$ infinitely often for every positive integer $d$.

Let $F$ be the [field](SigmaTablesConstants.lean) of rational germs of logarithmic height $O(\log M)$ which, for each fixed $\epsilon>0$, lie along $u$ on lists of size at most $M^\epsilon$ depending only on $M$. By [SigmaBay.exclusion](SigmaBayExclusion.lean), for **every** positive integer germ $T\le M^{1+o(1)}$,
$$
 x_p\notin \operatorname{acl}(F(T)).
$$
The closure is relative to the rational ultrapower. In particular, this holds for each prime factor of $x_p=a(qr)^2$, since $a,q,r$ lie between $M$ and $MH^{16}$. It does not show that every counterexample has such a description. The exclusion leaves higher-dimensional descriptions and the growth and termination problems open.

## From recurrence to an affine return

Call a length subpower if it is at most $M^{1/d}$ along $u$ for every fixed positive integer $d$. A listed sequence lies along $u$ in lists of every such size, depending on the level.

1. [Extend the interval](SigmaBaySegment.lean). For any subpower horizon, a slightly lower level $W=M^{1-o(1)}$ works throughout. All prime factors exceed $W$ and all consecutive pairs obey the permitted transition conditions. The [proof](SigmaBaySlow.lean) uses disjoint increments of the increasing orbit and the full-density hypothesis. The [height](SigmaBayTransfer.lean) and [field](SigmaBayStart.lean) bounds survive this change. Thus [integral trajectories and divisor recovery](SigmaBayTrajectories.lean) apply at any subpower index, including indices beyond the original run.
2. It suffices to rule out a balanced divisor $T$ of $x_p$ satisfying the dependence. Indeed, under dependence on any admissible parameter, [one-step recovery](SigmaGaleRun.lean) puts every starting prime in the same line. If any of them lies outside $F$, exchange gives dependence on that prime. If all lie in $F$, so does the product, and any prime works.
3. [Normalize](SigmaFoamNormalize.lean) to a subpower modulus $D$ and a listed integer polynomial $J$ of degree at most five, with $t=\lfloor T/D\rfloor$ broad and $J(t)=x_p$. There are [short returns](SigmaBayReturns.lean) to any listed label and full-measure event. Indeed $p/M$ is [at most subpower](SigmaBayIndex.lean) by the [lower growth bound](SigmaQuintEventual.lean). Pack the intervals between consecutive equally labelled positions within each quotient using the residues modulo $M$.
4. Keep $J,D,H$ fixed at the return $p+h$ with $h>0$ subpower. The [new quotient](SigmaBayLoop.lean) $t'$ of the returned divisor belongs to the line of $t$ by divisor recovery and has height exponent at most one. Thus $t'=f(t)$ for a [listed affine polynomial](SigmaBayAffine.lean) $f$ with subpower slope denominator. For the integral path $P_j$ starting at $P_0=J$, the identity at the broad point yields the [polynomial identity](SigmaBayComposition.lean) $P_h=J\circ f$. Strict increase gives $\deg J>0$.

## The finite obstruction

Work with a trajectory through $m=h^2$ with a root-free disk of radius $h+2$ around $t$ for every state. Write $L=W$ for its lower bound on prime factors. We have $h\le L$ and $5h(D_f^5+1)<L$ for the denominator $D_f$ of the slope of $f$.

* **Leading coefficients.** The degree stays fixed. For a nonconstant factor, replacing a power by the geometric sum preserves its leading coefficient. For a positive constant prime factor the coefficient strictly increases. The [relative gain](SigmaKeelGain.lean) $r$ over $h$ transitions satisfies $1\le r$ and $r(L-5h)\le L$ by [composition](SigmaKeelRun.lean). As $r$ is the slope raised to the degree of $J$, its denominator is at most $D_f^5$. The [rational gap](SigmaKeelRational.lean) forces $r=1$. Hence all three initial prime factors come from positive-degree polynomials, forcing degree five. The slope is one, so [the return is an integral translation](SigmaKeelTranslation.lean) $P_h(X)=J(X+B)$ with $B=t'-t\ne 0$.
* **Second coefficients.** Write $c(P)$ for the coefficient immediately below the leading term divided by the leading coefficient, or zero for constants. It is additive under multiplication. A quintic translation gives $c(P_h)-c(J)=5B$. In each transition the change is a sum of at most [three reciprocal slopes](SigmaKeelDrift.lean), one for each distinct linear prime factor. Consequently $5|B|\le 3h$.
* **Overlapping translates.** As $|B|\le h$, the root-free disks allow us to orient every prime polynomial both at $t$ and at $t+B$. The [uniqueness of the successor](SigmaTideSwap.lean) then [propagates the translation](SigmaKeelShift.lean) throughout the overlap. For each $j<h$ a linear divisor of slope $s$ of $P_j$ gives an [integer progression](SigmaKeelIterate.lean) of divisors at $j+kh$ for $0\le k<h$, with step $sB$.
* **Contradiction.** If $0<|sB|<h$, this progression hits a multiple of $|sB|+1$ [by reduction modulo that integer](SigmaKeelResidues.lean). Roughness rules this out. Thus [every reciprocal slope](SigmaKeelSteep.lean) has absolute value at most $|B|/h$. Summing the changes gives $5|B|\le3|B|$, a contradiction. See [the finite lemma](SigmaKeelNoShift.lean) and [the application to the orbit](SigmaBayIndependent.lean).

## Verification

Follow the [replay instructions](README.md#reproduction) with `--target SigmaBayExclusion`. The dependency closure contains 2,567 application modules and 916 OpenAI Math modules. The [individual check record](checks/bay.log) covers the 44 additions in Lean 4.34.1.
