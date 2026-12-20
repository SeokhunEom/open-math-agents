# Uniqueness at the quartic boundary

Consider primes $a,q,b,r,c,z>N$ with $aq^2,br^2,cz^2\le N^5$, $z\equiv2\bmod3$, and
$$
br^2+1=(a+1)\Phi(q),\qquad cz^2+1=(b+1)\Phi(r),\qquad \Phi(w)=w^2+w+1.
$$
Use sequences of samples with $N\to\infty$ on an ultrafilter. Equalities, growth and membership are understood along that ultrafilter. Let $F$ be the field of [table constants](TABLES.md) of logarithmic height $O(\log N)$. Write $L$ for the rational ultrafield, and $E$ for the relative algebraic closure of $F(a,q)$ in $L$. A value in $L$ is regular if its reduced denominator is $N^{o(1)}$.

[**SigmaBorder.unique**](SigmaBorderUnique.lean) assumes $br^2\le N^{4+o(1)}$ and $r,z\in E$. It has two distribution hypotheses on $(a,q)$.

* [Broadness](SigmaTablesBroad.lean) excludes lists of size $O(N^{1-\delta})$ for every fixed $\delta>0$.
* [Genericity](SigmaLookupAll.lean) requires some fixed positive integer $k$ such that the pair is algebraically independent over each lookup field with labels from a list of size at most $N^{1/k}$. Given the label and $N$, any element of that field can be specified by a subpower list. The Lean statement also allows $k=0$ with the corresponding stronger hypothesis.

Suppose $t\ne0$ has logarithmic height $o(\log N)$ and $x,y\in E$ are regular with $|y|\ge N^{1-o(1)}$. Then
$$
xy^2+1=(a/t^2+1)\Phi(tq) \quad\Longrightarrow\quad t=1.
$$
This eliminates a nontrivial change of scale. It does not assert that the alternative outputs are equal to the original ones. The result concerns this two-dimensional case and leaves the orbit problem open.

## Denominators and sizes

Choose commuting derivations $P,Q$ over $F$ dual to $a,q$. Write $J(f,g)=r(Pf\,Qg-Qf\,Pg)$. For regular $f,g\in E$, [the two estimates](SigmaSharpComponents.lean) for a nonzero $J$ give
$$
\operatorname{den}(J)\le N^{o(1)}\frac{aq}{Nr},\qquad
|\operatorname{num}(J)|\le N^{o(1)}\frac{|fg|}{N}.
$$
The common denominator of [three values](SigmaBorderCost.lean) $J(x,q),J(y,q),J(f,g)$ is at most $N^{1+o(1)}$, by interpolation with integer slopes. If the denominator of one value is $N^{1+o(1)}$, then [the bases](SigmaBorderSizes.lean) $q,r$ are $N^{1+o(1)}$ and [the cofactors](SigmaBorderSaturated.lean) $a,b$ are $N^{2+o(1)}$.

Suppose the denominator of $J(f_0,g_0)$ attains this exponent and $|f|,|f_0|\le N^{s+o(1)}$, $|g|,|g_0|\le N^{v+o(1)}$, with $s,v\ge1$. Then [the size bound](SigmaBorderBilinear.lean) is $|J(f,g)|\le N^{s+v-2+o(1)}$. First control the two mixed values by [varying one slope](SigmaBorderSavings.lean). A violation for $J(f,g)$ would persist at every fixed pair of shifts $f+i f_0,g+j g_0$, forcing a fixed saving on the denominators by the numerator estimate. [Interpolating twice](SigmaBorderGrid.lean) contradicts the original exponent.

## The outgoing prime

The [first differentiated equation](SigmaBorderIdentity.lean) reads $rW+2bU=\Phi(q)$ with $W=J(b,q), U=J(r,q)$. If $U/r$ is integral at $r$, then $W$ has a pole there. This [clears every Jacobian after multiplication by $r$](SigmaBorderClear.lean). In particular $U/r$ becomes regular. Now $|W|\le N^{1+o(1)}$ and [the equation bounds $|U|$](SigmaBorderSlow.lean) by $N^{o(1)}$. Hence $U=0$. The [next differentiated equation](SigmaBorderNext.lean) then forces $z$ to divide $\Phi(q)\Phi(r)$, impossible since $z\equiv2\bmod3$. Thus [$U/r$ is not integral at $r$](SigmaBorderTransverse.lean).

For $t\ne1$ let
$$
G(X)=t^2(t+1)X^3+t(t+1)^2 X^2+(t+1)\Phi(t)X+\Phi(t).
$$
If $y$ is divisible by $r$, [elimination](SigmaBorderDiscrepancy.lean) makes $G(q)/r^2$ regular after removing the factors $q,t-1$ which are units at $r$. The derivation $J(r,-)$ kills $r$ and has at worst a simple pole on regular elements of $E$. Applying it to this quotient [forces $G'(q)$ to vanish modulo $r$](SigmaBorderDifferentiate.lean). The [translated discriminant](SigmaBorderMultiple.lean) must vanish as well, although its nonzero value would be a unit there. Its [factorization](SigmaBorderCubic.lean) is
$$
-t^2(t+1)^2\Phi(t)(3t^6-3t^5+10t^4+5t^3+10t^2-3t+3).
$$
The [sextic is positive](SigmaBorderSextic.lean) and $G=1$ for $t=-1$. Hence [$y$ is a unit at $r$](SigmaBorderAvoid.lean).

## The normalized motion

Let $M$ clear $J(x,q),J(y,q)$ and an arbitrary $J(f,g)$ as above. [Differentiating the alternative](SigmaBorderDivision.lean) makes $Mr/y$ regular. Cancel $r$ and use the lower bound on $|y|$ to see that $M/y$ has subpower height. Thus $yJ(f,g)$ is regular, including $yJ(x,q)$. Repeating the calculation now shows that [the denominator of $J(y,q)$ alone](SigmaBorderPaid.lean) attains exponent one. In particular $|y|=N^{1+o(1)}$.

On a [finite presentation](SigmaBorderPresentation.lean), take the spans over $F$ of regular elements with height at most $(1+o(1))\log N$ and $(2+o(1))\log N$ respectively. They have [finite dimension and are stable](SigmaBorderSpaces.lean) under the bracket $[f,g]=-yJ(f,g)$ with the first input from the smaller span. Put $D=[q,-]$, $A=\Phi(q)$ and $B=\Phi(tq)/t^2$. Then $D(br^2)=Ary$, $D(xy^2)=Byr$. The [original](SigmaBorderOriginal.lean) and [alternative](SigmaBorderCompeting.lean) derivative conditions follow by divisibility at $b,r$ and the size of $x,y$. At $q$ the [normalized residual](SigmaBorderResidue.lean) $xy^2-(B/A)br^2$ has order one. Now [the model](SigmaBorderModel.lean) contradicts the [two-transition obstruction](SigmaForkFlowNoFork.lean) in [SigmaBorderExclusive](SigmaBorderExclusive.lean).

See [reproduction](README.md) and the [kernel replay log](checks/replay-quintic.log).
