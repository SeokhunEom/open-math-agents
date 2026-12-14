# Differential obstructions for a square transition

Let $\Phi(T)=T^2+T+1$. In a run of prime pairs the first transition is

$$ b r^2+1=(a+1)\Phi(q). $$

Here are two results motivated by the problem of keeping both primes in every pair comparable to a growing scale. Both are algebraic. Neither asserts that the required differential structure exists for an arbitrary collection of integer points.

## Inverses forced by a finite-dimensional space

Let $F$ be an algebraically closed field of characteristic zero, $K/F$ a field extension, and $\{u,v\}$ a [Poisson bracket](SigmaWeightAll.lean#L107) on $K$ over $F$. Let $V$ be a finite-dimensional $F$-linear subspace of $K$ closed under this bracket. Suppose $q,a,r,b\in V$ satisfy the transition above, $rb\ne0$, and $\{q,a\}=r$.

**[Theorem](SigmaSpectrumAll.lean#L847).** The algebra $F[V]\subseteq K$ contains $1/r$ or $1/b$. In particular, if all four functions are in a subalgebra in which neither output is invertible, no bracket-stable finite-dimensional subspace of that subalgebra can contain them with this normalization.

This is a statement about functions. Taking the four entries to be ordinary rational constants cannot give the assumed bracket. The normalization is suggested by differentiating a family at fixed $q$. At a point with prime $r$, $\Phi(q)$ is coprime to $r$, so any integral tangent vector with $dq=0$ has $r\mid da$.

### The derivative alternative

Write $D=\{q,-\}$. Differentiating the transition yields

$$ D(r^2 b)=\Phi(q)r,\qquad 2b D r+r D b=\Phi(q). $$

In fact [the first equation suffices](SigmaSpectrumAll.lean#L697) to give either $D r=\lambda r$ for $\lambda\in F$ or $D b=0$, even with $\Phi$ replaced by any nonconstant separable polynomial $P$ with $P(q)\ne0$. In the first case $\Phi(q)=r(2\lambda b+D b)$, and in the second case $\Phi(q)=2b D r$. Substitution into the original equation gives [the inverse explicitly](SigmaSpectrumAll.lean#L765).

### Leading generalized eigenvectors

[Decompose](SigmaSpectrumAll.lean#L425) $r$ and $b$ for the operator $D$ on $V$. A nonzero generalized eigenvector of weight $s$ has depth $n$ if $(D-s)^n$ is the last power that does not kill it. The weight and depth of a product are [the sums of the respective weights and depths](SigmaSpectrumAll.lean#L107). Indeed, for depths $n,m$ the final derivative of the product is the product of the two final derivatives times $\binom{n+m}{n}$.

Choose an [additive map to the rationals](SigmaSpectrumAll.lean#L463) separating the finitely many weights and zero. Call the image the grade. Leading components are [unique](SigmaSpectrumAll.lean#L240) and [multiply](SigmaSpectrumAll.lean#L307).

If any weight of $r$ is nonzero, reverse the grading if necessary so its highest weight $p$ has positive grade. Write $t$ for the highest weight of $b$. The product $r^2b$ cannot have top weight zero, since differentiating it produces a component of strictly positive grade. Thus its leading component retains its weight and depth under $D$. Comparing with $P(q)r$ gives $2p+t=p$ and $2n+m=n$, so $t=-p$ and both top depths vanish. For the leading components $f,v$ of $r,b$ respectively, one finds $pfv=P(q)$. See [the balance identity](SigmaSpectrumAll.lean#L344).

Every weight of $r$ now has [positive grade](SigmaSpectrumAll.lean#L521). Otherwise the lowest grade of $r^2b$ would be strictly below that of $r$ and negative, so differentiation could not remove it.

### No intermediate weights

Set $g=pv$. The eigenvectors $f,g$ have opposite weights $p,-p$ and $fg=P(q)$. We show that [every eigenvalue on the space is an integer multiple of $p$](SigmaWeightAll.lean#L279). This leaves only the top weight in $r$.

Start at any nonzero eigenvector of weight $s$. Apply $\{f,-\}$ until the last nonzero term $w$, of weight $\nu=s+np$. This stops because [the weights increase by $p$](SigmaWeightAll.lean#L134) at each step and there are only finitely many eigenvalues. Similarly, repeated application of $\{g,-\}$ eventually kills $w$. Put $\delta=(pg)^{-1}\{g,-\}$. We have $\delta q=1$, and $\delta$ also eventually kills $w$. Bracketing $fg=P(q)$ with $w$ gives

$$ P(q)\delta w=(\nu/p) P'(q)w. $$

For $\alpha=\nu/p$, set $U_0=1$ and $U_{j+1}=(\alpha-j)P'U_j+PU_j'$. Then [direct induction](SigmaWeightAll.lean#L65) gives $P(q)^j\delta^j w=U_j(q)w$. If no earlier $j$ equals $\alpha$, then $U_j$ stays coprime to $P$. Since $\delta q=1$, $q$ is transcendental over $F$. Thus vanishing of an iterate [forces $\alpha$ to be a nonnegative integer](SigmaWeightAll.lean#L81), as needed.

If $r$ has only weight zero, so does $b$. Differentiating $r^2b$ lowers its depth by exactly one since the right hand side is nonzero. Now $2n+m-1=n$, giving [either $D r=0$ or $D b=0$](SigmaSpectrumAll.lean#L653).

## An integral determinant for two transitions

Consider also $cz^2+1=(b+1)\Phi(r)$. Write $\Gamma(q,a)=(a+1)(2q+1)$. An integral tangent vector here means six integers satisfying

$$
\begin{aligned}
\Phi(q)da+\Gamma(q,a)dq&=r^2db+2br\,dr,\\
\Phi(r)db+\Gamma(r,b)dr&=z^2dc+2cz\,dz .
\end{aligned}
$$

Assume $\gcd(\Phi(q),z)=1$. On any three such vectors, [the determinant of the three rows](SigmaTangentAll.lean#L58) $dq,da,dr$ is divisible by $r^2 z$. Indeed, multiplying it by $\Phi(q)$ gives $r^2$ times the determinant with $db$ in place of $da$. The second equation makes that determinant divisible by $z$ since $\gcd(\Phi(r),z)=1$.

Let $N,M$ be positive integers with $r,z\ge N$, $r$ prime and $r\nmid d$. Take [four directions](SigmaTangentAll.lean#L118), with scalar $d$. On the first two prescribe $(dq,da)=(0,d\cdot r),(d\cdot r,0)$, and on the last two prescribe $(dr,db)=(0,d\cdot z),(d\cdot z,0)$. Require the four entries $dq,da,dr,db$ in each vector to have magnitude at most $MN$. Assume $\gcd(r,z)=\gcd(r,2b)=1$ and $6M^3<r$.

**[Alternative](SigmaTangentAll.lean#L483).** At least one of the following holds.

* There are $i,j$, not both zero, of magnitude at most $6M^3$ with
  $$z\mid i\Phi(q)-j\Gamma(q,a),\qquad
    z\mid i\Phi(q)^2\Phi(r)+j(2q+1)((r^2-1)\Phi(r)-r^2).$$
* All three-row minors above vanish, and the determinant of $dr,db$ on the first two directions is $krz$ with $1\le |k|\le2M^2$.

The [cofactor identity](SigmaTangentAll.lean#L175) gives a short relation as soon as any minor is nonzero, by dividing all minors by $r^2z$. In the other case the two-dimensional determinant is nonzero and divisible by $z$. Unless it is also divisible by $r$, [the third direction gives a short relation](SigmaTangentAll.lean#L334). Reducing either relation modulo $z$ and [eliminating $a,b$](SigmaTangentAll.lean#L459) gives the two congruences.

## Scope and verification

The determinant statement assumes the directions are supplied. To apply the inverse theorem to chains one also needs a suitable function field model, closure under the bracket, and a finite dimension bound. These steps and the termination problem remain open here.

The proofs use only Mathlib. Run [check-spectrum.py](check-spectrum.py) with the Lean binary and matching built Mathlib checkout.

```sh
python3 check-spectrum.py --lean "$LEAN" --mathlib "$MATHLIB"
```

Add `--packages "$PACKAGES"` when Lake's package directory is separate. The reports for [Lean 4.33.1](checks/spectrum-4.33.1.log) and [Lean 4.34.1](checks/spectrum-4.34.1.log) each cover the same three source hashes, 96 axiom checks and three kernel replays. On 4.33.1 the transitivity lemma for the coefficient bound also uses classical choice and the quotient axiom. The script checks that difference explicitly. See also the [combined replay](checks/replay-spectrum.log).
