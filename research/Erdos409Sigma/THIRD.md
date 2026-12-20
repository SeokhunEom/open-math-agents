# Propagation of three independent coordinates

For a prime chain in the sense of [the finite problem](WIDE.md), use the notation
$$
(a,q)\longrightarrow (b,r)\longrightarrow(c,z)\longrightarrow(d,w)\longrightarrow(e,v),
\qquad br^2+1=(a+1)\Phi(q),\qquad\Phi(X)=X^2+X+1.
$$
All primes are greater than $N$ and all states are at most $N^5$. Follow the [table field conventions](TABLES.md) along an ultrafilter with $N\to\infty$. Let $F$ be the field of table constants of height $O(\log N)$ and $E(a,q,r)$ the relative algebraic closure of $F(a,q,r)$ in the rational ultrafield. All results here assume $(a,q)$ avoids lists of size $O(N^{1-\delta})$ for each fixed $\delta>0$, and $aq^2\le N^{4+o(1)}$.

* **Two transitions.** If $a,q$ are algebraically independent over $F$ and $br^2\le N^{4+o(1)}$, then [$r$ avoids every subpower list](SigmaTripleStepFresh.lean).
* **Three transitions.** Suppose $a,q,r$ are algebraically independent over $F$. Then [$b,r,z$ are algebraically independent](SigmaTripleStepForward.lean), $E(b,r,z)\subseteq E(a,q,r)$ and $q,r,z=N^{1+o(1)}$. Moreover, for every nonzero $f\in F[T]$, [the reduced denominator of $f(r)/z$ is divisible by $z$](SigmaResidue3Avoid.lean).
* **Four transitions.** Keep the three-variable independence hypothesis and assume $br^2\le N^{4+o(1)}$. For the $F$-derivation $Q$ with $Qb=Qr=0$ and $Qq=1$ on $E(a,q,r)$ there exists a nonzero $s$ of logarithmic height $o(\log N)$ giving [the identity](SigmaTripleStepMotion.lean)
$$
\Phi(q)Qz=szw.
$$

## The volume estimate

Let $t=r$ in the three-variable case. For the two-step assertion we argue by contradiction when $r\in F$ and take $t=z$, provisionally assuming that $a,q,z$ are algebraically independent. With partial derivatives dual to $a,q,t$, write
$$
J(f,g,h)=r^2 z\det\frac{\partial(f,g,h)}{\partial(a,q,t)}.
$$
A regular element has reduced denominator $N^{o(1)}$. On regular elements of $E(a,q,t)$, $J$ [preserves regularity](SigmaJac3Bracket.lean) and has [size](SigmaJac3Size.lean) at most $|fgh|N^{-1+o(1)}$ for nonzero output.

The [three-dimensional estimate](SigmaVolume3Shared.lean) uses simultaneous affine congruences and a common set of coefficients, as in the [two-dimensional argument](DOUBLE.md). For an auxiliary modulus $M$ just below $N$, include a coordinate $u$ satisfying $Mu=C+a+Bq+Ht$. Besides the original triple, use the first coordinates $u,b,cz^2$. Their differential factors are $1/M,\Phi(q)/r^2,\Phi(q)\Phi(r)/r^2$ respectively. This pays for $Mr^2z$ at [every finite place](SigmaLocal3Finite.lean). The last coordinate $cz^2$ is in the field even before $c$ and $z$ are known separately. The [real place](SigmaLocal3Real.lean) tests both the original triple and the desired Jacobian. Two ranges of moduli give the [denominator and size bounds](SigmaJac3Basic.lean). For $t=r$ the test on the original triple also [bounds the three bases](SigmaJac3Orders.lean).

## Transversality and propagation

With $t=r$, the [three-step saving](SigmaTripleStepMargin.lean) implies [$z\in E(a,q,r)$](SigmaTripleStepAlgebraic.lean). Whenever $z\in E(a,q,t)$,
$$
z J(c,q,t)+2c J(z,q,t)=\Phi(q)\Phi(r).
$$
Since $z\equiv2\bmod3$, the right side is a unit at $z$. Thus [$J(z,q,t)/z$ cannot be integral there](SigmaJac3Residue.lean). This immediately excludes $t=z$. When $r\in F$ and $a,q$ are independent it follows that $z$ is algebraic over $F(a,q)$. But then the [two-dimensional transversality result](SigmaBorderTransverse.lean) rules out $r\in F$. This proves the first assertion.

For $t=r$ take commuting derivatives $P,Q$ dual to $b,q$ while fixing $r$. Then $J(f,g,r)=z\Phi(q)(Pf\,Qg-Qf\,Pg)$. Suppose $Qz=0$. On regular elements killed by $Q$, the operator $D=zP$ [preserves regularity](SigmaThirdKilled.lean). To see the denominator mechanism, for such an $f$ use $J(f,-,r)=Df\cdot\Phi(q)Q$. Since $Q(Df)=0$, iteration with $(2q+1)^2=4\Phi(q)-3$ makes $(Df)^m\Phi(q)$ regular for every positive $m$. This forces $Df$ to be regular. The size bound then puts $Dz$ in the field of subpower height, and transversality makes it nonzero. Repeated differentiation of $zDc+2cDz=\Phi(r)$ [contradicts the bound on $Dc$](SigmaThirdPropagate.lean). Thus $Qz\ne0$, which proves [independence at the next step](SigmaJac3Independence.lean).

For four transitions, applying the three-step result once more gives $w\in E(a,q,r)$. The two subsequent transition equations [make $J(b,z,r)/(z^2w)$ regular](SigmaThirdRatio.lean). Its size is at most $N^{o(1)}$, proving the formula. Finally $J(z,q,-)$ fixes $z$, takes $r$ to a unit at $z$, and preserves regularity. [Differentiation](SigmaResidue3Stable.lean) followed by induction on the degree excludes every polynomial congruence in the three-step assertion.

These are conditional results on short chains. The orbit problem remains open. See [reproduction](README.md) and the [kernel replay log](checks/replay-quintic.log).
