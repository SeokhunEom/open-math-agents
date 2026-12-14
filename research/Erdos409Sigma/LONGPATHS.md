# A uniform power saving for long quintic polynomial paths

Fix any integer $k\ge500$. For every sufficiently large $N$, let $K^k\ge N^{130}$. Take arbitrary pairs $(Q_i,A_i)$ of nonconstant rational polynomials in the same parameter for $0\le i\le K$, satisfying
$$
X_i=A_iQ_i^2,\quad \deg X_i=5,\quad
X_{i+1}+1=(A_i+1)(Q_i^2+Q_i+1).
$$
The last condition is an identity for every $i<K$. Let $S$ consist of integer inputs $0\le t\le N^2$ where all $Q_i(t),A_i(t)$ are primes greater than $N$ and $X_i(t)\le N^5$. Then [the number of such inputs](SigmaLongPathsAll.lean#L315) satisfies
$$
|S|^{19k}\le N^{19k-1}.
$$
The threshold is independent of $K$ and of the coefficients. In particular any prescribed positive power of $N$ as a lower bound on length suffices, by taking $k$ large enough. No assumptions are needed about residues, the order of the two primes, or which coordinate is linear at each step.

For at most $N^{1/(38k)}$ such paths at the same $K$, there is [one list](SigmaLongPathsAll.lean#L410) of at most $N^{1-1/(38k)}$ signed pairs containing the first difference $(q_1-q_0,a_1-a_0)$ for every realized run. In fact [any one observation](SigmaLongPathsAll.lean#L358) per realized input and path has this cardinality bound.

## Why a translated return obstructs prime values

For an integral path with common leading coefficient $L\ne0$, assume $B\ge2$, $|L|\le B$, $2|L|^5\le B^2$, $K\ge B^{130}$ and $N\ge B^{68}$. First suppose no two consecutive bases $Q_i$ are quadratic. We show that [fewer than](SigmaTranslatedAll.lean#L343) $B^{250}$ distinct natural inputs can be realized, even without a parameter bound.

1. **A single safe input.** If a polynomial $P$ starts above one and an integer translation of magnitude at most $R$ takes it to one or below, the intermediate value theorem puts a real root of $P-1$ within distance $R$ of the input. Hence [at most](SigmaSafeSamplesAll.lean#L83) $\deg(P)(2R+1)$ starting integers need to be removed. A union over both coordinates of rows $0$ through $B^{62}$ with $R=B^{140}$ costs less than $B^{250}$. If there are at least that many inputs, [choose one](SigmaSafeSamplesAll.lean#L188) where both translated coordinates always exceed one throughout this prefix.
2. **Repeat a segment.** The [translated return](LOCALSHAPE.md) supplies $i<j\le B^{62}$ and $|z|\le B^{66}$ such that row $j$ is row $i$ at input shifted by $z$. The states at the chosen input strictly increase, so [$z\ne0$](SigmaTranslatedAll.lean#L164). When an integer factorization $Y X^2=a q^2$ has $Y,X>1$ and $a,q$ prime, it forces $X=q,Y=a$. This [propagates equality](SigmaTranslatedAll.lean#L104) of the translated factors with the actual prime pair through the whole segment. At each return use the translation once more. Thus [at time](SigmaTranslatedAll.lean#L139) $i+m(j-i)$ the actual prime pair is row $i$ evaluated at $t+mz$, as long as both the available time and the translation radius suffice. This argument does not assume that the later polynomials themselves repeat.
3. **Force a divisor.** The linear coordinate at $i$ has nonzero integer slope $s$ dividing $L$. Its resulting values [form a progression](SigmaTranslatedAll.lean#L255) with nonzero step $D=sz$, $|D|\le B^{67}$. For $0\le m\le |D|$ the time and translation bounds above hold. The step is $1$ or $-1$ modulo $|D|+1$, so [some value](SigmaTranslatedAll.lean#L209) is divisible by that modulus. This is impossible because every value is prime and exceeds $N\ge |D|+1$.

## Getting the integral model

A single prime sample already [excludes consecutive quadratic bases](SigmaLongPathsAll.lean#L115) for $N\ge23$. Change variables to each linear cofactor and apply the [quadratic calculation](TURNING.md), which would force $q>a^2$ despite $q\le N^2<a^2$.

If $|S|^{19k}>N^{19k-1}$, [keep the same substitution and samples](SigmaLongPathsAll.lean#L240) throughout the [integrality argument](LOCALSHAPE.md). It yields an integral model with $|L|^{19k}<N^6$ and more than $\sqrt N$ retained inputs. Put $B=2|L|^3$. For sufficiently large $N$ we have $B^k\le N$, hence $B^{130}\le K$, $B^{68}\le N$ and $B^{250}\le\sqrt N$. This contradicts the integral bound above.

## Scope and replay

The theorem assumes polynomial identities for the length under consideration. It does not establish the fixed-length hitting conjecture for general prime runs, or termination of the divisor-sum iteration.

The [ten-module script](check-longpaths.py) checks source hashes, axiom reports and kernel replay with Mathlib. Logs are available for [Lean 4.33.1](checks/longpaths-4.33.1.log) and [Lean 4.34.1](checks/longpaths-4.34.1.log). The [full replay](checks/replay-longpaths.log) includes 916 OAI modules and 58 applications on 4.34.1.
