# Algebraic dependence of all three primes at a known state

Let $G(t)=t^2+t+1$. At a state $X=a(qr)^2$ with distinct primes, the next state in the divisor-sum iteration is $Y=(a+1)G(q)G(r)-1$. Suppose $y^2\mid Y$ for some large prime $y$.

**[SigmaAccord.spaces](SigmaAccordCapture.lean) and [SigmaAccord.triple](SigmaAccordTriple.lean).** Work with the [table constants](TABLES.md) $F$ and the [scale hypotheses](SigmaCargoTrace.lean) used below. There is a set $T$ of at most $2w+1$ generators such that $E=\operatorname{acl}(F(T))$ contains the starting value. For every [qualifying triple](SigmaCargoPair.lean) with $X\in E$ the following hold simultaneously.

* If **any one** of $a,q,r$ belongs to $E$, all three and $Y$ belong to $E$.
* Adjoin **any one** of $a,q,r$ to $E$. The other two primes and $Y$ are algebraic over the resulting field.
* The same $E$ retains the [one-root conclusion](SigmaCargoCapture.lean) for all the transitions described below.

The case in which $a,q,r$ all lie outside $E$ remains open. The theorem bounds the number of independent parameters for a split of a known input. It does not prove that every later input belongs to $E$.

## The missing direction

The earlier two-root argument below left open what happens if only $a$ is known. In this case $u=qr$ is known as well, by algebraic closure. More generally take a known positive multiplier $c$ and a known product $u=qr$ of distinct primes, ordered $q<r$, with $Y=cG(q)G(r)-1=by^2$ and $cu^2\le M^w$. The logarithmic direction $Dq=q$, $Dr=-r$, $Dc=0$ gives

$$DY=-c(r-q)\big(2(q+r)+u+1\big).$$

Write $H=2(q+r)+u+1$. At $y$, either $DY$ is a unit, or there is a [vanishing cut](SigmaDuetCritical.lean) $A=r-q$ or $H$ with nonzero derivative modulo $y$. Choose $r-q$ first when possible, as then $D(r-q)=-(r+q)$ is a unit. In the other case $DH=-2(r-q)$ is a unit. The respective constant expressions

$$J_0=\big(c(u^2+u+1)-1\big)^2-4cu,\qquad J_1=3c(u-1)^2-4$$

[vanish modulo $y$](SigmaDuetInvariants.lean) in the respective cases. For the second, $J_1=4Y-cH^2$. For the first, substitute $r=q$ and factor. [Both](SigmaDuetBound.lean) are positive and at most $9(cu^2)^2$. If $j,k$ are the [orders](SigmaDuetOrders.lean) of $A,J$ at $y$, then $A^k/J^j$ is a unit and its logarithmic derivative has a pole. This gives a [full prime of gain](SigmaDuetPrice.lean) even in the critical cases.

The [combined rows](SigmaAccordRow.lean) always fix a product of two coordinates. An ordinary row uses $(q,aq)$, and a paired row uses $(q,r)$. Both therefore fit the [same triangular determinant](SigmaAccordDeterminant.lean). A cofactor outside $E$ can be [adjoined first](SigmaAccordFree.lean) at zero cost by using $X^2=a^2(qr)^4$. A paid paired row would then be possible if either squared prime were still transcendental. Independent copies and the budget rule out $w+1$ such gains, giving [simultaneous saturation](SigmaAccordLimit.lean).

## The earlier two-root estimates

Write $G(t)=t^2+t+1$. Two results apply at a term $a(qr)^2$ with three distinct primes. The first gives a field in which every such **known input** makes the two roots dependent. The second constrains how the two roots can vary when one of them is still transcendental.

### A common field

Use the field $F$ of [table constants](TABLES.md), with scale $V\to\infty$ and $M=L(V)$, $M\le V\le M^2$. Suppose a broad positive starting value $X_0$ satisfies $X_0\le M^w$, for a fixed natural $w$. All sample assumptions hold on sets in the ultrafilter. There is a finite set $T$ of at most $2w+1$ elements such that $E=\operatorname{acl}(F(T))$ contains $X_0$ and satisfies the following simultaneous conclusions.

* [One unknown root](SigmaCargoCapture.lean). Suppose $X=ax^2\in E$, $c\in E$ and
  $$
  Y=by^2=c(a+1)G(x)-1.
  $$
  Here $a,x,y$ are prime, $a\ne x$, $c,b$ are positive integers, $x,y>M\ge\max(256,6w+1)$, $cX\le M^w$. Then $x,a,Y\in E$.
* [Two unknown roots](SigmaCargoDependence.lean). Suppose $X=a(qr)^2\in E$, $a,q,r$ are distinct primes, $q,r,y>M\ge\max(256,6w+1)$, $3X\le M^w$, and
  $$
  Y=by^2=(a+1)G(q)G(r)-1
  $$
  for a prime $y$ and positive integer $b$. Then $r\in\operatorname{acl}(E(q))$ and $q\in\operatorname{acl}(E(r))$. If either root lies in $E$, then $a,q,r,Y\in E$.

The exact hypotheses are in [Cell](SigmaCargoCell.lean), [Pair](SigmaCargoPair.lean), and [Scale](SigmaCargoTrace.lean). The field is supplied by [spaces](SigmaCargoCapture.lean). The conclusion leaves open the case of two mutually dependent roots outside $E$.

#### Critical reductions

At a single step with $ax^2$ and $c$ fixed, use a derivative giving $D x=x$. Then $D Y=c(2x^2+x-a(x+2))$. A critical prime $y$ divides the second factor. Modulo $y$,
$$
2cG(x)^2=x+2,\qquad 2G(x)^2cax^2=x^3(2x+1).
$$
The two equations [force the vanishing](SigmaCargoDiscriminant.lean) of a quartic in $(c,cax^2)$ whose value on the actual integers is [positive and bounded](SigmaCargoBound.lean). At a multiple root of $2cG(x)^2-x-2$, use $x^2+3x+1$, whose derivative cannot also vanish at $y$. Taking powers of the chosen polynomial and the quartic in the [ratio of their valuations](SigmaCargoOrders.lean) gives a unit with logarithmic derivative of order at most $-1$. This supplies [one full prime](SigmaCargoPrice.lean) at a critical place.

For a pair of independent new roots first adjoin $q$ at [zero cost](SigmaCargoUnit.lean) using $ar^2$ at the place of $q$. The next row uses the known multiplier $G(q)$ and input $ar^2$. Thus an extension by one or two new generators earns at least $\log M$. The [determinant budget](SigmaCargoBudget.lean), [independent copies](SigmaCargoIndependence.lean) and [greedy construction](SigmaCargoLimit.lean) rule out $w+1$ extensions.

### A height bound in the dependent case

[**SigmaIncline.slope_bound**](SigmaInclineHeight.lean) is a separate estimate for a finite ordered family. Use logarithmic scale $H\to\infty$ and algebraically independent coordinates $(z_j,q_i)$ over the rationals, all of height $O(H)$. At each index $i$ let $q_i,r_i$ be distinct odd primes coprime to the positive integer $a_i$. Assume $a_i(q_ir_i)^2$ is algebraic over the parameters $z$ and the earlier roots $q_j$, and $r_i$ becomes algebraic after also adjoining $q_i$. Define
$$
 s_i=q_i\,\frac{\partial_{q_i}r_i}{r_i}.
$$
For every $\varepsilon>0$, along the ultrafilter,
$$
 \sum_i h(s_i)\le\sum_j \operatorname{cost}(z_j)+\operatorname{charge}(\mathbb Q,\mathbb Q)+\varepsilon H.
$$
The heights and support costs here are taken on rational representatives. A positive integer parameter costs at most the logarithm of its radical. The absolute charge is fixed.

Indeed the logarithmic derivatives of $q_i,r_i,a_i$ along the normalized coordinate direction are $1,s_i,-2(1+s_i)$. At each finite place one can [choose a unit](SigmaInclineEarn.lean) attaining at least $\max(1,|s_i|)$ in absolute value for the logarithmic derivative. At infinity the first two choices suffice. Combining columns in a [triangular Jacobian](SigmaInclineMatrix.lean) gives the bound. The [affine corollary](SigmaInclineAffine.lean) replaces $h(s_i)$ by $\log q_i$ if $r_i=c_iq_i+d_i$, the coefficients are algebraic over the earlier coordinates, $c_i\ne0$ and $q_i$ does not divide its denominator.

## Verification

Run the [checker](README.md#reproduction) with `--target SigmaAccordTriple` for its 452 application dependencies including the target. The separate `--target SigmaInclineAffine` uses 430. Both use the 916 pinned OpenAI Math modules and Lean 4.34.1. The [verification record](checks/accord.log) covers the 73 applications added here. This is supplementary work on [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). Termination remains open.
