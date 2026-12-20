# A ninth-power test for prime chains and the two remaining cases

Consider the exact prime chains of [Erdős 409, R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). At sites $0\le i\le L$ the distinct primes $a_i,q_i>N$ satisfy $a_i\equiv1\bmod12$, $q_i\equiv2\bmod3$, and $X_i=a_iq_i^2\le N^5$. The transition for $i<L$ is
$$
X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
Call a list short if its size is at most $N^{d/(d+1)}$ for a fixed positive integer $d$. At each level the same list must work for all the indicated chains.

## Two tests

Fix $k\ge1$. Consider these conditions on a single input.

$$
B_i:\quad a_i^{9k}\le N^{8k-1}q_i^{10k},
\qquad
G_i:\quad a_i^{10k}\le N^{12k+1}q_i^{8k}.
$$

Suppose $B_i$ holds at every input $0\le i<L$ and every $h+1$ consecutive inputs contain a site satisfying $G_i$, for a fixed $h\ge0$. For a sufficiently long fixed length $L$ and all sufficiently large $N$ there is a short list hitting [a state](SigmaAlderPaper.lean#L548) $X_i$ with $i<L$ and one hitting [an actual signed pair](SigmaAlderPaper.lean#L554) $(q_{i+1}-q_i,a_{i+1}-a_i)$. For a list of [three consecutive minima](SigmaAlderPaper.lean#L648) one may take one more transition and apply the same two conditions only on the inputs before the last transition. These conclusions require no auxiliary polynomial equations.

[**SigmaAlder.reduction**](SigmaAlderPaper.lean#L798) shows that for any $0\le\alpha<\beta$ the unrestricted signed pair problem is equivalent to the conjunction of the following two hitting problems. As in the original question the length and the saving are existential and may be chosen separately.

* **Strip.** $B_i$ holds and $G_i$ fails at every input. [Necessarily](SigmaAlderPaper.lean#L893) $k>2$ for $N>1$, and
$$
N^2<a_i<q_i^2,\qquad X_i^k>N^{4k+2},\qquad N^{28k+19}<q_i^{28k}<N^{38k-1}.
$$
* **Recurring violations.** For each fixed $h>0$ allow only chains with $(a_i a_{i+1})^\beta>N^{2(\beta+\alpha)}$ at all edges and with a failure of $B_i$ in every $h$ consecutive inputs.

To see this, first assume the strip problem and use its length as the gap bound for $G_i$. For chains entirely satisfying $B_i$ one can [combine two short lists](SigmaAlderPaper.lean#L750) according as there is a full strip interval or the gap bound holds. For arbitrary chains first impose [large products](OAK.md). Use the length just obtained as the gap bound for violations of $B_i$ and combine the two lists again. Both remaining problems for general $k$ and the termination question are open.

## An improved estimate for quartic paths

As in [Rowan](ROWAN.md), write $X=AQ^2$, $X'=A'R^2=(A+1)\Phi(Q)-1$, where $\Phi(Z)=Z^2+Z+1$. Translate an integral sample to zero and write
$$
Q=x+cT,\quad R=y+dT,\quad A=a+sT+bT^2,\quad L_0=bc^2.
$$
For a quartic path $L_0$ is common to all rows. Evaluating at the double root $-y/d$ with $y\ne0$ and $\gcd(y,d)=1$ we use $z=dx-cy$, $U=z^2+dz+d^2$ and $V=by^2-syd+(a+1)d^2$. Then
$$
UV=d^4,\qquad(ds-2by)U+Vc(2z+d)=0.
$$

[**SigmaHolly.divides**](SigmaHollyPaper.lean#L67) proves
$$
d^{18}\mid b^9 c^4 U^2.
$$
Indeed the two identities imply
$$
U^2by^2=(a+1)d^2U^2-d^4U+d^4 c(2z+d)y.
$$
At any prime $p$ write $e=v(c), f=v(d), g=v(b)$. If $e\ge f>0$ then $v(z)\ge f$ when $z\ne0$ and $v(U)\ge 2f$. The right hand side is divisible by $p^{6f}$. Hence $6f\le g+2v(U)$. Adding four times the [earlier inequality](ROWAN.md) $3f\le e+2g$ proves the claim here. For $e<f$ the earlier proof already gives $2f\le g$.

For prime samples with $16|L_0|\le N^2$, on [some edge of three](SigmaHollyPaper.lean#L228), $|z|\le18|d|$ by the real estimates on successive double roots. Thus $|U|\le343d^2$ there and
$$
|cd|^{14}\le343^2|L_0|^9.
$$
At one endpoint we get $|c|^{10}\le343^2|b|^9$ using its own coefficients. For this row with its successor, if $16|L_0|\le N^2$ and $a^9\le B^8x^{10}$ with $B\ge1$, then [the next base](SigmaHollyPaper.lean#L375) satisfies $y\le64B|d|$. For large $y/|d|$ the argument uses $x|d|\le2|c|y$ and $|b|y^2\le4a|d|^2$, then takes ninth powers.

Consequently on [five integral rows](SigmaHollyPaper.lean#L436) there are at most $64B+1$ samples meeting the conditions. Passing to a progression as in Rowan, [the rational version](SigmaHollyPaper.lean#L553) gives $|S|^{2r}\le N^{2r-1}$ for the samples on any rational quartic path when $r\ge6$ is fixed and $0<B^r\le N^{r-1}$.

## From equations to hits

In the [rigid path argument](RIGIDPATHS.md) a quintic has a cubic cofactor at one of the first two sites. There $a^9\le N^8 q^{10}$ and $aq^2\le N^5$ imply $a^{14}\le N^{33}$, sufficient for the existing cubic count. Combining with the quartic result gives [**SigmaHolly.ratio_lists**](SigmaHollyListPaper.lean#L240). For six transitions with $B_i$ at all seven sites, suppose each of the first three pairs lies on some curve in the same list of at most $N^{1/(768k)}$ nonzero equations of fixed bounded bidegree. Then at least one of those three pairs is in $J\cup E$ where $|J|^{48}\le N^{47}$ and $|E|^{64k}\le N^{64k-1}$, uniformly for all those chains.

[**SigmaAlder.cover**](SigmaAlderPaper.lean#L439) needs only [two window conditions](SigmaAlderPaper.lean#L353) to remove the equations.

1. Every $h+1$ inputs have a site $i$ such that $NX_i^D\le(Nq_iq_jq_t)^D$ for all later inputs $j,t$, allowing $j=t$.
2. Every $H+7$ inputs have seven consecutive sites satisfying $B_i$.

Here $D>0,h,H\ge0$ are fixed. The first condition bounds the rank after the initial window by two over the exact coefficient field as in [Oak](OAK.md). The rank drop over the larger field of subpower lists then gives a window of $H+3$ sites of rank below two. Starting the second condition there supplies seven sites with the first three marked by plane equations. The marked bound contradicts avoidance of all short state lists.

For the tests at the top take $H=0$ and $D=28k$. Where $G_i$ holds, $X_i^{10k}\le N^{12k+1}q_i^{28k}$. For each later input $j$, $X_i^{9k}\le X_j^{9k}\le N^{8k-1}q_j^{28k}$. [Multiplying](SigmaAlderPaper.lean#L484) the first inequality and two instances of the second gives condition 1.

## Reproduction

Use the [pinned sources](README.md#reproduction) and keep the sibling directory `Erdos409Tone`. The [checker](check_alder.py) checks source hashes and axiom reports and replays the kernel on the required dependencies and applications.

~~~sh
python3 -u check_alder.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~

The quartic result through [SigmaHollyPaper](SigmaHollyPaper.lean) only requires Mathlib. Its local import chain also checks with Lean 4.33.1 in this order.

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
~~~
