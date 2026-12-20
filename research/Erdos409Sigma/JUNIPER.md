# Prime orders in quartic paths and a new cofactor bound

Consider the exact prime chains of [Erdős 409, R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). At sites $0\le i\le L$ the distinct primes $a_i,q_i>N$ satisfy $a_i\equiv1\bmod12$, $q_i\equiv2\bmod3$, and $X_i=a_iq_i^2\le N^5$. The transition for $i<L$ is
$$
X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
Call a list short if its size is at most $N^{d/(d+1)}$ for a fixed positive integer $d$. At each level the same list must work for all the indicated chains.

## Which chains have short hitting lists

Fix $k\ge1$. At each input $0\le i<L$ consider
$$
B_i\quad a_i^{67k}\le N^{52k-1}q_i^{82k},\qquad
G_i\quad a_i^{82k}\le N^{112k+1}q_i^{52k}.
$$
If every input satisfies $B_i$ and every $h+1$ consecutive inputs contain an instance of $G_i$, there are short lists of [states](SigmaJuniperPaper.lean#L407) and [signed pairs](SigmaJuniperPaper.lean#L413) hitting every such chain. Here $h\ge0$ is fixed. The length $L>h$ can be chosen independently of $N$, and the result holds for all sufficiently large $N$. A state hit uses $X_i$ with $i<L$. A signed hit uses $(q_{i+1}-q_i,a_{i+1}-a_i)$. A [third list](SigmaJuniperPaper.lean#L511) hits triples of consecutive minima $\min(q_j,a_j)$ if one more transition is available.

Compared with [Alder](ALDER.md), this permits a larger upper bound on $a_i$ for $B_i$ at large $q_i/N$. The requirement $G_i$ for the recurring sites is correspondingly tighter. The statements apply separately.

[**SigmaJuniper.reduction**](SigmaJuniperPaper.lean#L610) proves that for any integers $0\le\alpha<\beta$ and any $k\ge1$, the full signed hitting problem is equivalent to obtaining short signed hitting lists in both of these cases.

* All inputs satisfy $B_i$ and fail $G_i$. Every such input [satisfies](SigmaJuniperPaper.lean#L707), for $N>1$,
$$
N^2<a_i<q_i^2,\qquad N^{60k+2}<X_i^{15k},\qquad
N^{3240k+149}<q_i^{3240k},\qquad q_i^{216k}<N^{298k-1}.
$$
* For each fixed $h>0$, every $h$ consecutive inputs contain a failure of $B_i$, and $(a_i a_{i+1})^\beta>N^{2(\beta+\alpha)}$ at every edge.

Each list may have its own length and saving. For the proof, the length required for the first case serves as a gap bound for $G_i$ on the chains satisfying $B_i$ throughout. This gives a list for all such chains. Its length then serves as a gap bound for failures of $B_i$ in the [large product case](OAK.md). The general cases and termination remain open.

## The new quartic estimate

Write $\Phi(T)=T^2+T+1$. In the integral quartic model the pairs are polynomials with $A'R^2=(A+1)\Phi(Q)-1$. Here primes on letters indicate the next row. Translate a common sample to zero. Write
$$
Q=x+cT,\qquad A=a+sT+bT^2,\qquad R=y+dT,\qquad A'=a'+s'T+b'T^2,\qquad L_0=bc^2=b'd^2.
$$
The slopes are nonzero, each sampled base is positive and coprime to its slope, and each sampled cofactor is at least three. Put $z=dx-cy$, $U=z^2+dz+d^2$ and $V=by^2-syd+(a+1)d^2$. The double root $-y/d$ and the cubic coefficient give
$$
UV=d^4,\qquad (ds-2by)U+Vc(2z+d)=0,\qquad
s'd^3=bcd(2x+1)+(ds-2by)c^2.
$$
At a prime $p$ write $e=v_p(c)$, $f=v_p(d)$, $g=v_p(b)$, $\ell=v_p(L_0)$ and let $j$ denote the order of the following slope.

1. When $4f>\ell+v_p(3)$ and $e<f$, [the next slope](SigmaFernPaper.lean#L397) satisfies $f+3j\le\ell+v_p(3)$. In fact if $4f,4j$ both exceed $\ell+v_p(3)$ then [necessarily $e=f$](SigmaFernPaper.lean#L388). This uses the cubic coefficient in addition to the two double root equations.
2. When all bases are $2$ modulo three and all cofactors are $1$ modulo three, [every interior slope](SigmaCypressPaper.lean#L361) satisfies $4f\le\ell+1$ and $f\le\min(e,j)$ at $p=3$. Thus [all interior slopes have equal order at three](SigmaCypressPaper.lean#L371).
3. For four successive slopes $A_0,B_0,C_0,D_0$ put $G=A_0^6-729C_0^6$. If $4v_p(D_0)>\ell+2v_p(3)$ and $v_p(D_0)\le v_p(C_0)$, part 1 forces equal orders on the first three slopes. With $k_0=\lceil(4v_p(D_0)-\ell)/2\rceil$, [the congruence](SigmaIvyPaper.lean#L285) is
$$
p^{6v_p(A_0)+k_0}\mid G.
$$
It comes from two consecutive congruences for $c^6+27d^6$. To obtain these, [use](SigmaIvyPaper.lean#L100) $v_p(U)\ge2f+k_0$, $v_p(V)\ge g+k_0$, $v_p(ds-by)\ge g+k_0$ at the relevant edges, and combine the cubic coefficient with the two norm congruences.

If $A_0,C_0$ are interior then $G\ne0$ by part 2. Let $U$ now refer to the final edge $(C_0,D_0)$. Combining the [local inequalities](SigmaIvyPaper.lean#L310) gives
$$
A_0^{24}B_0^{48}C_0^{134}D_0^{86}\mid L_0^{67} U^{26}G^4 3^4.
$$
The [divisibility theorem](SigmaIvyPaper.lean#L530) only requires $G\ne0$ in place of the residue conditions. With seven successive rows, [choose](SigmaIvyPaper.lean#L697) a final edge among the last three where $|z|\le18|d|$, so $|U|\le343D_0^2$. Use $|G|\le730\max(|A_0|,|C_0|)^6$. For the least absolute slope $m$ among the last six rows this gives
$$
m^{216}\le343^{26}730^4 3^4 |L_0|^{67}.
$$
In particular the slope exponent falls from $9/28$ to $67/216$.

## From slopes to signed pairs

For $16|L_0|\le N^2$ and $B\ge1$, require $a^{67}\le B^{52}x^{82}$ on eight successive prime rows. With the residue conditions above, there are [at most $1024B+1$ integer parameters](SigmaIvyPaper.lean#L943). At a row with slope $m$ we have $|c|^{82}\le343^{26}730^4 3^4 |b|^{67}$. For $y\ge1024|d|$, combine this with $x|d|\le2|c|y$ and $|b|y^2\le4a|d|^2$ to get $y\le1024 B|d|$. The possible $y$ lie in one progression. Passing to [rational paths](SigmaIvyPaper.lean#L1077) retains a power saving if $B^r\le N^{r-1}$ for fixed $r\ge6$.

For fixed bidegree bound and a family of at most $N^{1/(4992k)}$ nonzero bivariate equations, consider ten consecutive sites satisfying $B_i$ with the first three each on one of those curves. [Two lists](SigmaIvyListPaper.lean#L239) of at most $N^{47/48}$ and $N^{1-1/(416k)}$ prime pairs together hit one of the first three sites. The degree-five case uses $a^{108}\le N^{257}$, obtained by multiplying the cofactor test by $a^{41}$.

To [remove the curve hypotheses](SigmaJuniperPaper.lean#L296), it suffices that every $H+10$ consecutive inputs have ten consecutive instances of $B_i$, and every $h+1$ inputs have a site $i$ with $N X_i^D\le(N q_i q_j q_t)^D$ for all later inputs $j,t$ (possibly equal). Here $H,h\ge0,D>0$ are fixed. The rank argument of [Alder](ALDER.md) uses a window of $H+3$ with rank below two over the field of subpower lists. The first three sites of a ten-site interval starting in this window then satisfy the curve hypotheses, contradicting avoidance of the two lists.

Finally, with $B_i$ throughout, take $D=216k$ and $H=0$. At a site with $G_i$ we have $X_i^{82k}\le N^{112k+1}q_i^{216k}$. At any later input $j$ we have $X_i^{67k}\le X_j^{67k}\le N^{52k-1}q_j^{216k}$. [Multiply](SigmaJuniperPaper.lean#L342) the first inequality with two instances of the second to obtain the required condition on $X_i$.

## Reproduction

Use the [pinned sources](README.md#reproduction) and keep the sibling directory `Erdos409Tone`. The [checker](check_juniper.py) checks source hashes and axiom reports and replays the kernel on the required dependencies and applications.

~~~sh
python3 -u check_juniper.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~

The quartic result through [SigmaIvyPaper](SigmaIvyPaper.lean) requires only Mathlib. Its local imports were also checked with Lean 4.33.1. The two builds gave matching axiom reports. The order is

~~~
SigmaLatticeAll
SigmaArcAll
SigmaMovingAll
SigmaTurningAll
SigmaIntegralPathsAll
SigmaSmallStepsAll
SigmaLocalShapeAll
SigmaSafeSamplesAll
SigmaTranslatedAll
SigmaLongPathsAll
SigmaLastRowsAll
SigmaShiftsAll
SigmaLocalLiftAll
SigmaShortStartAll
SigmaQuarticAll
SigmaHazelPaper
SigmaInletPaper
SigmaHollyPaper
SigmaFernPaper
SigmaCypressPaper
SigmaIvyPaper
~~~
