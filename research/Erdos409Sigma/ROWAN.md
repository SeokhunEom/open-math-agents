# Short lists for prime chains with a small ratio of cofactor to base

Consider the exact prime chains of [Erdős 409, R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). At sites $0\le i\le L$ the distinct primes $a_i,q_i>N$ satisfy $a_i\equiv1\bmod12$, $q_i\equiv2\bmod3$, and $X_i=a_iq_i^2\le N^5$. The transition for $i<L$ is
$$
X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
Call a list short if its size is at most $N^{d/(d+1)}$ for a fixed positive integer $d$. At each level the same list must work for all the indicated chains.

## Results

Fix an integer $k\ge3$. Say that site $i$ has small ratio if
$$
a_i^k\le N^{k-1}q_i^k.
$$
This includes every fixed saving $a_i/q_i\le N^{1-\delta}$ by taking $k$ large enough. It also follows from $q_i^{3k}\ge N^{4k+1}$ by the state bound.

* If all inputs $0\le i<L$ have small ratio, there is a short list hitting [a state $X_i$](SigmaRowanPaper.lean#L540) with $i<L$, and one hitting [a signed difference pair](SigmaRowanPaper.lean#L585) $(q_{i+1}-q_i,a_{i+1}-a_i)$. Here $L$ can be taken above any prescribed constant. Each conclusion holds for all sufficiently large $N$.
* If just the sites $0\le i<L-1$ have small ratio, there is a short list hitting [a triple of consecutive minima](SigmaRowanPaper.lean#L650) $(m_i,m_{i+1},m_{i+2})$, where $m_i=\min(q_i,a_i)$ and $i+2\le L$. This proves a restricted case of the [triple question](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R3.H1). Again $L\ge2$ is fixed before $N$.
* [**SigmaRowan.reduction**](SigmaRowanPaper.lean#L735) combines the first result with the [large product reduction](OAK.md). There exists $h>0$ depending only on $k$ such that, for **every** choice of integers $0\le\alpha<\beta$, the unrestricted signed pair question is equivalent to the question on chains satisfying both conditions below.
$$
(a_i a_{i+1})^\beta>N^{2(\beta+\alpha)}\quad(i<L),
\qquad
\forall i\ (i+h\le L)\ \exists j<h,\quad a_{i+j}^k>N^{k-1}q_{i+j}^k.
$$
The second condition ranges over complete windows $i+h\le L$. For example, take $k=\beta=100$, $\alpha=99$. All adjacent products must exceed $N^{3.98}$, and some ratio exceeds $N^{0.99}$ in every $h$ consecutive inputs. This case and the termination question are open.

## Two adjacent quartics

The new arithmetic ingredient is [**SigmaHazel.slopes**](SigmaHazelPaper.lean#L382). Write $X=AQ^2$ and $X'=A'R^2=(A+1)\Phi(Q)-1$ for integral quartics with $\Phi(T)=T^2+T+1$. Translate an integer sample to zero and put
$$
Q=x+cT,\quad R=y+dT,\quad A=a+sT+bT^2,\quad L_0=bc^2.
$$
If $y\ne0$ and $\gcd(d,y)=1$, then $(cd)^3\mid L_0^2$.

Indeed put $z=dx-cy$, $U=z^2+zd+d^2$ and $V=by^2-syd+(a+1)d^2$. The double root at $-y/d$ gives
$$
UV=d^4,\qquad (ds-2by)U+Vc(2z+d)=0.
$$
At a prime $p$ write $e=v_p(c), f=v_p(d), g=v_p(b)$. We prove $3f\le e+2g$.

1. If $e<f$, then $y$ is a unit, $v_p(z)=e$, $v_p(U)=2e$ and $v_p(V)=4f-2e$. The derivative identity gives $p^{2f}\mid ds-2by$. Adding $y(ds-2by)$ to $V$ gives $(a+1)d^2-by^2$, hence $g\ge2f$.
2. If $e\ge f$ and $3f>e+2g$, then $g<f$, $v_p(V)=g$ and $v_p(U)=4f-g\ge2f+2$. The derivative identity gives $p^{f+1}\mid 2z+d$. Now $4U=(2z+d)^2+3d^2$ implies $p^2\mid3$, a contradiction.

Thus $d^3\mid cb^2$, as required. In particular in one of two successive rows the absolute base slope is at most the absolute quadratic leading coefficient.

For $16|L_0|\le N^2$, prime samples above $N$ give coprimality and $4|d|\le N$. Bounds on $z,V$ and $ds-2by$ from the same two identities show that [when $|c|\le|b|$ and $a\le Bx$, we have $y\le(2B+10)|d|$](SigmaHazelPaper.lean#L472). The nonconstant linear polynomial $R$ allows at most $2B+11$ integral inputs. [Three rows](SigmaHazelPaper.lean#L657) suffice since applying this at the second row uses its successor.

[**SigmaHazel.sparse**](SigmaHazelPaper.lean#L808) passes to rational quartic paths of arbitrary coefficients. For $r\ge6$ fixed, $0<B^r\le N^{r-1}$, and $S\subset[0,N^2]$ of admissible samples with $a_i\le Bq_i$ on the first three rows, we get $|S|^{2r}\le N^{2r-1}$. Otherwise a common progression retains a set $T$ with $|S|^{4r}\le N|T|^{4r}$ and integral rows in the new variable. Then $|T|>2B+11$ and $|T|^8>N^7$. The leading coefficient estimate $|L_0||T|^4\ll N^5$ gives $16|L_0|\le N^2$ for large $N$, contradicting the integral count.

## Removing auxiliary equations

The [rigid path argument](RIGIDPATHS.md) also has quintic paths. On these one of the first two cofactors is cubic, and $a_i\le Nq_i$ implies $a_i^3\le N^7$. Combining the two counts gives [**SigmaHazel.ratio_lists**](SigmaHazelListPaper.lean#L257). For a run of five transitions with $q_1,q_2\equiv2\bmod3$ and small ratios at inputs $0$ through $4$, suppose each of the first three pairs lies on some member of a common list of at most $N^{1/(96k)}$ nonzero plane equations of fixed bounded bidegree. One of those three pairs then belongs to $J\cup E$, with $|J|^{48}\le N^{47}$ and $|E|^{8k}\le N^{8k-1}$.

To remove the equations, assume arbitrarily long chains avoid short state lists. Pass to the stable family of [broad states](FOURDIFF.md) avoiding every power-saving list. The [rank calculation](SigmaRowanPaper.lean#L160) starts with $X_0$ and selects two further independent inputs $q_i,q_j$ in time order. For $t=0,i+1,j+1$ we have $X_0^k\le X_t^k\le N^{k-1}q_t^{3k}$. Multiplying gives
$$
N X_0^k\le(Nq_0q_{i+1}q_{j+1})^k.
$$
Thus the exact coefficient rank is at most two by the rank bound with gaps. Dropping rank over the field of subpower lists gives a window of three sites of rank less than two. This puts each pair on a subpower list of bounded-degree equations. The preceding count [contradicts broadness](SigmaRowanPaper.lean#L365). Prime factorization and the transition recover the next two minima or the signed differences from a listed state.

Finally take $h$ from the small ratio signed pair theorem. After imposing large products, a chain either has $h$ consecutive small ratios, or satisfies the additional window condition. The union of the two short lists remains short after increasing $d$.

## Reproduction

Use the [pinned sources](README.md#reproduction) and keep the sibling directory `Erdos409Tone`. The [checker](check_rowan.py) checks source hashes and axiom reports and replays the kernel on the required dependencies and applications.

~~~sh
python3 -u check_rowan.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~

The quartic result through [SigmaHazelPaper](SigmaHazelPaper.lean) only requires Mathlib. Its local import chain also checks with Lean 4.33.1 in this order.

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
~~~
