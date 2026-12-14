# Differentiation along a shared prime

Write $U$ for an ultraproduct of the rationals, with $N\to\infty$ along its ultrafilter. As in the [Jacobian obstruction](BRACKETBOUND.md), a rational sequence is **light** when its denominator is subpower in $N$ and its logarithmic height is at most $\log N + o(\log N)$ as an upper bound. The height of $m/d$ in lowest terms is $\log\max(|m|,d)$.

## Statement

Say that $(q,a)$ is [rich over $q$](SigmaDenseAll.lean#L218) if every set of samples belonging to the ultrafilter contains arbitrarily many distinct values of $a$ at a single value of $(N,q)$. The value of $(N,q)$ may depend on how many are requested.

Assume this condition, $N\le q,a$ and $q,a$ light. Let $D$ be a derivation of $U$ over the rationals with $Dq=0$, $Da=1$. Suppose

$$P=br^2,\qquad DP=s,\qquad \gcd(r,s)=1,\qquad a\le Cr$$

for positive integer sequences $b,r,s$, fixed $C\ge1$, with $P$ algebraic over $\mathbb Q(q,a)$. Then the [normalized derivative theorem](SigmaSaturationAll.lean#L251) says

$$x\text{ light and algebraic over }\mathbb Q(q,a)\quad\Longrightarrow\quad rDx\text{ light}.$$

The scalar $r$ itself need not be algebraic over $\mathbb Q(q,a)$. The derivative bounds concern elements algebraic over the indicated rational function field. Enlarging the coefficient field to include all sequences of negligible height would require further justification.

## Why richness is available

The [sampling theorem](SigmaDenseAll.lean#L432) starts with a family of prime chains and linearly many marked positions along an unbounded set of levels. At each mark the first two pairs lie in $(N,CN]^2$ and another transition follows. One obtains a common ultrafilter for which each of these pairs is diffuse and rich over either of its two coordinates.

Indeed, the sets meeting every level in $o(N)$ positions form an ideal. Choose an ultrafilter avoiding that ideal. Each pair is distinct along one chain by strict increase of the states. A uniformly bounded number of distinct second coordinates over each first coordinate would give $O(\pi(CN))=o(N)$ positions by Chebyshev's bound. The same proof applies in the other direction.

## Proof of the derivative theorem

1. [Choose $k$ copies](SigmaCopiesAll.lean#L176) over a single $(N,q)$, for any fixed $k$. Every projection tends to the original ultrafilter. The $k$ inputs $a_j$ together with $q$ are algebraically independent over $\mathbb Q$. To see this, avoid any finite collection of active polynomial specializations over $q$ and earlier inputs. The sum of their degrees bounds the number of forbidden values. Richness permits these choices simultaneously with membership in any given large set, giving a second ultrafilter.

2. [Form a finitely generated field](SigmaSharedFrameAll.lean#L232) inside the new ultraproduct. Its transcendence basis is $q,a_1,\ldots,a_k$. The copies of $P,x$ are algebraic over their own pairs. [Transport of derivatives](SigmaSharedFrameAll.lean#L34) follows by extending derivations and using uniqueness on algebraic extensions. In the basis $d\log q,da_1,\ldots,da_k$, the [logarithmic determinant](SigmaSharedBoundAll.lean#L35) with the shared column $d\log q$ is a product. Choose $a_j,P_j$ or $x_j$ at each input. The corresponding factors are $1/a_j,s_j/P_j$ or $(Dx)_j/x_j$.

3. Multiply each factor by $r_j$ in the local comparisons. The product formula cancels this change in the sum over places. At a finite place with $r$ a unit, $r/a$ covers the local support penalty of $a$. Otherwise use $rs/P=s/(br)$. Coprimality makes $s$ a unit at this place, so the order of $r$ covers the support penalty. At infinity the first choice costs at most $\log C$.

4. Let $d(x)$ be the logarithm of the denominator and $u(x)=\max(0,\log|x|)$, taking $u(0)=0$. For $y=rDx$ define

$$E(x,y)=d(y)-2d(x)+\max(0,u(y)-u(x)).$$

The [third choice](SigmaExcessAll.lean#L242) detects any positive local contribution to this expression. [Summing](SigmaExcessAll.lean#L357) charges the support of $q$ only once. The [relative Jacobian bound](SigmaSharedBoundAll.lean#L154) now shows that if each copy has $E\ge\delta\log N$ then [$k\delta\le6$](SigmaSharedBoundAll.lean#L209). This uses the previously verified OAI Vojta modules.

5. [Arbitrary $k$](SigmaSaturationAll.lean#L203) excludes every fixed positive $\delta$. The [two height inequalities](SigmaExcessAll.lean#L88) give the conclusion. Zero derivatives are handled directly.

These single-derivative bounds leave a factor $1/r$ in the determinant of the two normalized derivatives. Controlling it and handling a possible third independent coordinate are separate issues.

## Reproduction

The [full replay](checks/replay-saturation.log) covers 916 OAI modules and 107 applications on Lean 4.34.1, including the six files linked above. See the [reproduction instructions](README.md).
