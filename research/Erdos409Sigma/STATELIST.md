# A common list from one quintic state value

A run has primes $q_i,a_i>N$, states $x_i=a_iq_i^2\le N^5$ and
$$
x_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
Fix $k\ge328$. For every sufficiently large $N$ and $K^k\ge N^{130}$, choose any family $W$ of at most $N^{1/(38k)}$ rational polynomials of degree five. Coefficients may depend on $N$ and $K$. Mark an index $j$ whenever
$$
x_j=P(t),\qquad P\in W,\quad t\in\mathbb Z,\quad 0\le t\le N^6.
$$

There is [one set of at most $N^{1-1/(76k)}$ signed differences](SigmaStateListAll.lean#L388) meeting the $K+3$ transitions starting at every mark on every run with that many transitions remaining. The pair at time $i$ is $(q_{i+1}-q_i,a_{i+1}-a_i)$. Only the state value at the mark is prescribed. The two prime factors, their relative sizes and the subsequent rows are unrestricted subject to the run conditions. The [exact pair version](SigmaStateListAll.lean#L328) meets a row among $0,\ldots,K+2$ from the mark.

In particular, the [graph version](SigmaStateListAll.lean#L454) needs just one visit to any of that many curves of the form $a=P(q)$ with $P$ cubic or $q=P(a)$ with $P$ quadratic. Increasing $k$ allows the length threshold to be any prescribed positive power of $N$.

## Uniformity before choosing the polynomials

For $k\ge68$ the [counting theorem](SigmaStateListAll.lean#L177) produces a single set $D_N$ of exact prime pairs, $|D_N|^k\le N^{327}$. For every eligible $K$ and every rational quintic $P$, there are at most $N^{1-1/(19k)}$ inputs $0\le t\le N^6$ from which **some** run with $x_0=P(t)$ avoids $D_N$ at all times $2,\ldots,K+2$. Each state determines its prime pair. Adding these initial pairs to $D_N$ proves the exact pair version. The successor state determines the next prime pair as well, giving the signed list when one additional transition is available.

## Why two steps of local lifting suffice

Put $B=\lfloor N^{1/k}\rfloor$.

1. For an integral quintic path with suitably small common leading coefficient $L$, the last row of three successive rows belongs, after an integer translation, to an [alphabet of size at most $B^{177}$](SigmaLastRowsAll.lean#L159). This uses [recovery from three rows](SigmaLastRowsAll.lean#L94). The product formula over the complex roots puts every input of interest within $2N$ of a root, so [at most 25 translates](SigmaShiftsAll.lean#L347) per row suffice to work with inputs in $[1,N]$.
2. The [one-step factorization bound](SigmaPrefixListAll.lean#L30) provides at most $B$ candidate pairs of polynomials per chart and at most $B$ exceptional inputs. A candidate realized at more than five distinct inputs [gives a new integral row](SigmaLocalLiftAll.lean#L175). A constant prime factor $p>N$ would give more than five roots modulo $p$ of a quintic whose leading coefficient is nonzero modulo $p$. Primitivity and the product identity then give integral factors with the same $L$.
3. Discard the other candidates' few samples, the exceptional inputs and the inputs too close to roots of the two coordinates minus one. The resulting [common set of pairs](SigmaLocalLiftAll.lean#L377) has size at most $B^{327}$. If a run avoids it from time two onward, [extend a compatible integral prefix](SigmaShortStartAll.lean#L150) one row at a time. The translated return and progression obstruction from [long paths](LONGPATHS.md) apply on the tail. This proves the [hit for a two-transition prefix](SigmaShortStartAll.lean#L217).
4. For a single integral quintic state with the same small leading coefficient bound, lift only the first two transitions on each of the 25 translates. There are at most $B$ candidates per translate and at most $B$ exceptional inputs. [At most five avoiding inputs](SigmaStateLiftAll.lean#L129) can correspond to any one candidate, since six yield precisely the required integral prefix. Thus at most [150 times $B$ integer inputs](SigmaStateLiftAll.lean#L275) can avoid the list.
5. Too many avoiding inputs for an arbitrary rational quintic yield [one common affine substitution](SigmaStateListAll.lean#L93) retaining more than $\sqrt N$ inputs and giving an integral state with $0<|L|^{19k}<N^6$. This gives the required leading coefficient bounds, and $150B\le\sqrt N$ gives the contradiction.

A separate [prefix theorem](SigmaPrefixListAll.lean#L207) works from agreement of the initial three rows with one of a family of quintic paths, with no polynomial description of the tail.

## Verification and scope

The [fourteen-module check](check-statelist.py) uses only Mathlib through [the conditional short prefix result](SigmaShortStartAll.lean#L398), assuming the stated one-step bound. Logs are available for [Lean 4.33.1](checks/statelist-4.33.1.log) and [Lean 4.34.1](checks/statelist-4.34.1.log). The [full replay](checks/replay-statelist.log) with 916 OAI modules and 65 applications on Lean 4.34.1 includes the unconditional statements, using the continuation results.

These statements do not guarantee a mark on every run. The general fixed-length hitting problem and termination remain open.
