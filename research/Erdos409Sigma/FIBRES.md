# Counting visits along a whole prime run

Consider any run of prime pairs $(q_i,a_i)$ with $q_i,a_i>N$, $X_i=a_iq_i^2\le N^5$ and
$$
X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
There is no length constraint in the counting theorems. All thresholds below are uniform in the coefficients, which can depend on $N$.

## Results

* **State values.** Put $d=24928$. For all sufficiently large $N$, take any family of at most $N^{1/d}$ rational polynomials of degree four or five. The [number of indices](SigmaVisitCountsAll.lean#L210) for which $X_i=P(t)$ with a member $P$ and some integer $0\le t\le N^6$ is at most $N^{1-1/(2d)}$. This includes [graphs](SigmaVisitCountsAll.lean#L224) $a=P_2(q)$, $q=P_2(a)$ and $a=P_3(q)$ of the indicated exact degrees.
* **Hitting lists.** For every fixed positive integer $k$, for all large $N$ and all $K$ with $K^k\ge N$, there is one [pair list](SigmaUniformMarksAll.lean#L193) and one [signed difference list](SigmaUniformMarksAll.lean#L206), each with at most $N^{1-1/d}$ entries, for the entire family. A mark at $j$ with at least $K+3$ transitions remaining forces a hit at some $j\le i<j+K+3$. We use the same $d$ for every $k$. This independence lets the length cost fit inside the saving.
* **Moving plane curves.** Fix $n$. Put $b=100320$. At a large scale take up to $N^{1/b}$ nonzero integer equations $Y(q,a)=0$ of degree less than $n$ in each variable. The [number of triple starts](SigmaPlaneVisitsAll.lean#L242) is at most $N^{1-1/b}$. Here a triple consists of three consecutive visits, possibly to different curves, with the second and third squared bases equal to $2$ modulo $3$. Lines parallel to the axes are allowed.
* **Single visits.** At a point on a curve, fix the smaller coordinate and view the equation as a polynomial in the other one. In case of a tie fix $q$. Count a single visit when this polynomial is nonzero for some witnessing equation. The [number of these visits and triple starts combined](SigmaFibresAll.lean#L239) is at most $N^{1-1/(2b)}$. The single-visit criterion has no residue hypothesis. It includes every visit if none of the curves contains a full line in a relevant direction.

The length-free bounds count indices within a run. The lists work across runs but require a growing search length. We do not prove that a general run has such a mark, that a fixed search length suffices, or that the divisor-sum iteration terminates.

## Why the quintic length can be shortened

Use the regular integral quintic paths from [the local shape argument](LOCALSHAPE.md). Write a row as $f=(Q,A)$ with state $AQ^2$. Its axis is the linear coordinate. The degrees are $(1,3)$ or $(2,1)$, and consecutive rows cannot both have a quadratic base. The common leading coefficient $L$ satisfies $0<|L|\le B$ and $2|L|^5\le B^2$. There is one natural sample $t$ giving prime pairs throughout the path. For this part assume both factors stay above one at all rational arguments at distance at most $B^{140}$ from $t$.

### Find many visits with a common normalized row

Let $s=2\tau(|L|^{10})$ and $W=2592s^{22}+1$. Each axis slope divides $L$. At a zero of the next axis with slope $c$, write the current axis value as $x/c$ with $x$ integral. The [transition identity](SigmaQuinticOffsetsAll.lean#L46) gives either $x^2+cx+c^2\mid L^5$ or $x+c\mid L^5$, according to the type. Compose both coordinates with the inverse of the first axis. The resulting triple of axes, leading coefficients, degree and a sign bit determine the normalized initial row when the middle base is linear. The [catalog](SigmaQuinticOffsetsAll.lean#L447) of normalized rows paired with their original axis slopes has at most $2592s^{17}$ entries.

Among the first $2W+1$ transitions there are at least $W$ usable starts. Hence one normalized row and slope occur [more than $s^5$ times](SigmaQuinticOffsetsAll.lean#L535). The quantity $2W+1$ [grows more slowly](SigmaQuinticOffsetsAll.lean#L600) than every fixed positive power of $B$.

### Recover integrality for a rational shift

Let $c$ be the repeated nonzero slope and let $P$ be the state of the normalized row. Then $D=|c|^5$ [clears its denominator](SigmaRationalMeshAll.lean#L36). The nodes are the actual prime values of the axes at $t$. They are distinct since the states grow strictly. There are more than $\tau(D)^5$ nodes. [Lattice extraction](SigmaRationalMeshAll.lean#L333) gives two in chronological order, $u,v$, such that $P(u+(v-u)T)$ has integer coefficients. Both signs of $z=v-u$ are allowed.

Change variables to $t+(z/c)T$ throughout the segment. At the first row the state is now integral. Each changed factor has denominator dividing $D$, coprime to both of its sampled prime values since $|c|\le B\le N$. For rational factors $A,Q$ write $F=DA$, $G=DQ$. If $AQ^2$ is integral, $D^3$ divides the product of the content of $F$ and the squared content of $G$. Those contents divide $Da$ and $Dq$ respectively, by evaluation at zero. Thus $D$ divides each content. This [separates the two factors](SigmaRationalMeshAll.lean#L104) and [propagates integrality](SigmaRationalMeshAll.lean#L180) along the segment. The second chosen row is the first shifted by [one unit](SigmaRationalMeshAll.lean#L662) on the new grid.

### Exclude a long replay

The two centers give $0<|z|\le B^{69}$. With both changed factors greater than one at integer nodes, uniqueness of a prime times a squared prime [replays the segment](SigmaRationalReturnAll.lean#L347). If its indices are $i<j$, then at times $i+m(j-i)$ the chosen linear coordinate gives primes $u+mz>N$. Only the first $M=(\tau(|z|)+1)^2$ terms are needed.

There is a [prime at most $M$ missing from $z$](SigmaShortProgressionAll.lean#L42). Otherwise the squarefree part of every integer from $1$ to $M$ divides $|z|$, allowing at most $(1+\tau(|z|))\tau(|z|)$ integers in this interval by the square times squarefree decomposition. One term of the progression is divisible by that prime. This is impossible for large $B$ since $M\le B\le N$.

Indeed for any fixed $k>0$, both $M^{2k}$ and $(2W+1)^{2k}$ are at most $B$ eventually. Their product bound gives $M(2W+1)\le K$ whenever $B\le K^k$, so every needed index is available. All displacements have size at most $B^{70}$. This [rules out a path of that length](SigmaRationalReturnAll.lean#L492).

## From the grid to actual visits

The same real-root windows that controlled integer displacements [also work for rational displacements](SigmaRationalReturnAll.lean#L58). This retains the [pair budget of $B^{327}$](SigmaRationalReturnAll.lean#L569) under the one-step lifting bound. As in the [state argument](STATELIST.md), take $B=\lfloor N^{1/h}\rfloor$ with $h\ge328$. The [input saving](SigmaUniformMarksAll.lean#L49) has denominator $19h$ independently of $k$. Adjoining the initial pairs of the remaining runs and taking a union over the family give denominator $76h$. Use $h=328$ and the [quartic bound](QUARTICLIST.md).

For the count let $K=1+\lfloor N^{1/(4d)}\rfloor$. Charge each marked index to a hitting pair and its distance to the hit, using the last pair for a short tail. Strict increase makes this [encoding injective](SigmaVisitCountsAll.lean#L47). If the list is $J$, the count is at most $(|J|+1)(K+3)$, which leaves the stated saving.

For the plane case apply the [rigid-path classification](RIGIDPATHS.md) to three-transition prefixes. Its residual paths give a state mark evaluated at the smaller prime. Outside a set of at most $2n$ times the family size of possible minima, a single visit suffices. The triple alternative bypasses those minima. At each exceptional minimum the [specialized root count](SigmaFibresAll.lean#L239) handles all equations that remain nonzero. The constants above use the parameter $110$ in the plane theorems.

## Checks

The [standalone check](check-fibres.py) replays 24 Mathlib modules through the conditional prefix theorem with [Lean 4.33.1](checks/fibres-4.33.1.log) and [4.34.1](checks/fibres-4.34.1.log). The [full replay](checks/replay-fibres.log) checks 916 OAI modules and 80 applications, including the lifting input and all four conclusions.
