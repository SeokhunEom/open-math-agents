# A logarithmic factor in the lower bound for R2.H2

Let $x_0=n>1$ and $x_{i+1}=\sigma(x_i)-1$. Suppose every divisor of each $x_i$ that is coprime to its cofactor is congruent to $0,1,4$ or $9$ modulo $12$.

[**SigmaLogGrowth.orbit**](SigmaLogOrbit.lean#L47) gives positive $K$ and a threshold $J$, both independent of $n$, such that either some $x_i$ is squarefree or

$$j^3\lfloor\log_2 j\rfloor<K x_j\quad\text{for every }j\ge J.$$

In particular [a subsequence with $x_j=o(j^3\log j)$](SigmaLogOrbit.lean#L74) suffices for the desired squarefree iterate. The possibility of a faster orbit remains open. All constants here are existential.

## Allowing larger prime coordinates

The [earlier argument](SUPERCUBIC.md) counted families of six-transition chains whose first six pairs each have coordinates at most $CN$. We now let the multiplier vary with the level $N$. Take any positive integer-valued [function $B$](SigmaTwoPartialsAll.lean#L140) such that $B(N)=o(\log N)$.

* [Chebyshev's estimate](SigmaLogFamily.lean#L19) gives $\pi(B(N)N)=o(N)$. If there were linearly many chains, distinct in each of the first four columns, the sampling argument would still produce arbitrarily large groups sharing either coordinate.
* The height estimates for such samples have [additional terms](SigmaVolumeTestAll.lean#L198) $\log B(N)$ and $2\log B(N)$. Both are negligible compared with $\log N$. This holds after taking any fixed number of copies over the same level, and the negligible losses add when attaching another coordinate.
* With these changes the [four-frame obstruction](NOFRAMES.md) applies unchanged. We obtain the [family estimate](SigmaLogFamily.lean#L100) for this varying cap.

## Getting a constant and a common threshold

Fix $k$. Let $P(N,c)$ state that every family under the level-$N$ bound $cN$ has size $s$ satisfying $ks<N$. Then $P(N,B(N))$ holds eventually for every such $B$.

The [diagonal argument](SigmaLogUniform.lean#L16) produces $D>0$ and $M$ with $P(N,c)$ whenever $N\ge M$ and $0<Dc\le\lfloor\log_2 N\rfloor$. Otherwise choose for each $i$ a failing pair $(N_i,c_i)$ with $N_i>i$ and $(i+1)c_i\le\lfloor\log_2 N_i\rfloor$. At each selected level keep one witness and use $1$ elsewhere. These choices give a positive function $B$ with $B(N)=o(\log N)$, since every fixed finite set of indices contributes only finitely many levels. This contradicts eventual success.

For $k=1$, take $c=\lfloor\lfloor\log_2 N\rfloor/D\rfloor$. The [eight-step argument](SigmaSupercubicAll.lean#L165) now applies if $x_{4096N}\le cN^3$. Write $w(j)=j^3\lfloor\log_2 j\rfloor$ and choose $K=8\cdot8192^3D$. At any sufficiently large index with $Kx_j\le w(j)$, take $N=\lfloor j/4096\rfloor$ and $b=2048N$. The [scale estimate](SigmaLogGrowth.lean#L20) gives the required cap, hence $256x_b\le x_j$.

As $4\le b$ and $j\le4b$, we have $w(j)\le256w(b)$. Thus $Kx_b\le w(b)$. Strong induction gives $j^4\le M_0^4x_j$ at every index satisfying $Kx_j\le w(j)$, for a suitable common threshold $M_0$. This implies $j\le M_0^4 \lfloor\log_2 j\rfloor$ at every positive such index, which [fails eventually](SigmaLogOrbit.lean#L34).
