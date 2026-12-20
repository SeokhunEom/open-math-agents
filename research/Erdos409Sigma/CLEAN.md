# Growth below eleven thirds

Let $x_0=n>1$ and $x_{i+1}=\sigma(x_i)-1$. Suppose every unitary divisor of every $x_i$ has residue $0,1,4$ or $9$ modulo $12$. If the orbit has no squarefree term, [**SigmaCleanGrowth.eventual**](SigmaCleanGrowthEventual.lean) proves that for all nonnegative integers $C,d,e$ with $3d<2e$ there is $J$ independent of $n$ such that
$$
Cj^{3e+d}<x_j^e \qquad(j\ge J).
$$
Thus $x_j/j^\gamma$ tends to infinity for every real $\gamma<11/3$. The same file gives a squarefree term if a single such power bound in the other direction holds on a subsequence. This leaves open [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) for faster orbits.

[**SigmaCleanSeries.hitting**](SigmaCleanSeriesHitting.lean) proves the finite statement in [WIDE](WIDE.md) for the larger range $3d<2e$. At every position the distinct primes $a_i,q_i>N$ obey $a_i\equiv1\bmod12$, $q_i\equiv2\bmod3$, $a_iq_i^2\le N^5$, $(a_iq_i)^e\le N^{2e+d}$. Set $X_i=a_iq_i^2$ and $\Phi(q)=q^2+q+1$. The transitions are $X_{i+1}+1=(a_i+1)\Phi(q_i)$. A set of at most $N^{k/(k+1)}$ states hits every such chain of $4m+4$ transitions for all sufficiently large $N$ and $m\ge C(1+\lfloor\log_2(N^5)\rfloor)$. Here $k,C$ depend only on $d,e$. The [orbit argument](SigmaCleanGrowthOrbit.lean) uses $X_i^e\le N^{3e+d}$ to supply the product bound in each slow block.

## Control by counting

Use the two-sided word and the field $F$ of constants as in [HALF](HALF.md). Work in the ultrafield of rational numbers. For each sample let $K=\lfloor N^{1/60}\rfloor$ and $B=\lfloor 2 X_0/N^2\rfloor$. At every fixed offset, [comparison of products](SigmaThickComparison.lean) gives $X_0/2\le X_i\le 2 X_0$ on the ultrafilter. In particular $0<B\le N^5$, $BN^2\le4X_i$, and both coordinates are in $[0,B]$. Call an element *small* if its representatives are nonnegative integers at most $B$ on the ultrafilter. Call it *controlled* if its representatives have denominator at most $K$ and absolute value at most $K^2B$.

1. [Triangular obstruction](SigmaPackBoxWidth.lean). Fix a finite family of generators $s_1,\dots,s_h$. Let $f_i$ be $F$-linear maps and $v_i$ elements in the span of the generators. Suppose $f_i(s_j)$ is small for all $i,j$ and $f_i(v_j)$ is small for $i<j$. If every $f_i(v_i)$ fails to be controlled, then the number of rows is bounded in terms of $h$ alone.
2. For a sufficiently large fixed number of rows $b$, [compare](SigmaPackBoxExponent.lean) the $K^b$ choices of coefficients $0\le c_i<K$ with the at most $(bKB+1)^h$ vectors of sums on the generators. Choose two distinct coefficient vectors with equal sums separately in each sample. Their [equalities transfer to the whole span](SigmaPackBoxSpan.lean) since output multiplication by any ultrafield element preserves $F$-linearity. At the last differing index $j$, the [diagonal evaluation](SigmaPackBoxDiagonal.lean) gives a nonzero integer multiple of $f_j(v_j)$ with multiplier of absolute value at most $K$ and value of absolute value at most $bKB\le K^2B$.
3. On a long interval of [minimal recurring rank](SigmaControlledMinimum.lean), every subinterval of a fixed length $h_0$ spans the whole space $W$. Finite types give repeated blocks with lag $p\ge2$. With offsets starting at the first copy, write $I=[0,m)$ and $J=[0,m+p]$. Ask that every linear map small on the coordinates in $I$ be controlled on those in $J$. If this fails, record a map and a violating coordinate, then search inside $I$. [Nested descent](SigmaControlledDichotomy.lean) would produce the forbidden triangular array using the coordinates in the last length-$h_0$ interval as generators. Thus there is a [successful block](SigmaControlledFlat.lean) matched through offset $m$ inclusive.
4. The matching acts as a [linear endomorphism](SigmaControlledLinear.lean) $g$ on $W$. If all matches through $k-1$ are known for $k>m$, write $j=z+bp$ for $j=k,k+1$ with $m+1\le z\le m+p$. Then $g^{b+1}$ takes each coordinate in $I$ to an actual coordinate, since $i+bp\le j-2$ for $i\in I$. Applying it at $z$ [controls the images at both new positions](SigmaControlledBuffer.lean).

## Identifying the next prime

At the target of the first new match write $a,q$ for the actual primes and $r$ for the next base. The [forced shape](SigmaThickTransport.lean) of the first image is $a/t^2,tq$ with $t\in F^\times$. Write $x,y$ for the next image. Then $xy^2+1=(a/t^2+1)\Phi(tq)$. Both $x,y$ and $tq$ are controlled. The incoming place shows the denominator of $t$ is coprime to $q$, hence at most $K$.

Suppose $t\ne1$. Then $y$ is a [unit at the prime $r$](SigmaAlternateSeparate.lean). Write $P$ for the derivation dual to $a$, with $Pq=0$, and $R(z)=rPz$. Put $\eta=d/e$. For each fixed nonnegative integer $j$, the denominator of $x+jy$ is at most $K^2$. The [Jacobian price](SigmaCleanDerivative.lean) bounds the denominator of $R(x+jy)$ by $N^{\eta+4/60+o(1)}$. The [slope argument](SigmaCleanBudget.lean) gives the same bound for the joint denominator $D$ of $R(x),R(y)$. In particular $8DK^7<N$.

Differentiate the step and [eliminate the cyclotomic factor](SigmaCleanDivision.lean) to obtain
$$
Dr/y=(a+t^2)(yD R(x)+2xD R(y))-Drxy.
$$
The right side has [denominator at most $K^6$](SigmaCleanDenominator.lean). Cancelling the prime gives $|y|\le DK^6$. But $aq^2\le2(|x||y|^2+1)$ and $BN^2\le4aq^2$ [contradict](SigmaCleanObstruction.lean) $|x|\le K^2B$ and $8DK^7<N$. Thus [the scale equals one](SigmaCleanUnique.lean). The match [extends](SigmaControlledAfter.lean), giving a [simultaneous recurrence](SigmaControlledRecurrence.lean) and the [finite length bound](SigmaCleanSeriesLength.lean).

See [reproduction instructions](README.md) and the [kernel replay log](checks/replay-quintic.log).
