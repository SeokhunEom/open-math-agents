# A divisor bound on quartic paths

Let $Q_i$ be linear and $A_i$ quadratic with primitive integer coefficients. Suppose $X_i=A_i Q_i^2$ has the same nonzero leading coefficient $L$ in every row and
$$
X_{i+1}=(A_i+1)(Q_i^2+Q_i+1)-1
$$
as polynomials for $0\le i<K$. Assume that at one natural input the rows take natural values and the outgoing cofactors $A_i$ take values at least three. Then the [number of transitions](SigmaQuarticAll.lean#L347) satisfies
$$
K\le 16\,\tau(|L|^2)^3,
$$
where $\tau$ counts positive divisors. There is no dependence on any other coefficient. For $|L|\le N^d$ and fixed $d$, the length is [at most $N^{1/k}$](SigmaQuarticAll.lean#L406) for every fixed positive integer $k$ and all sufficiently large $N$.

## Counting normalized graphs

Write $A_i=P_i(Q_i)$, so $P_i$ is a rational quadratic. Let $c,s$ be the slopes of $Q_i,Q_{i+1}$ and let $w$ be the zero of $Q_{i+1}$. Write $Q_i(w)=x/s$ with $x$ integral. Then $c^2,s^2\mid L$. At $w$ the transition gives
$$
(A_i(w)+1)(Q_i(w)^2+Q_i(w)+1)=1,
$$
so [clearing denominators](SigmaQuarticAll.lean#L129) gives $x^2+sx+s^2\mid s^4\mid L^2$.

The two slopes, this divisor and one sign bit determine $Q_i(w)$. The normalized polynomial $(P_i(T)+1)(T^2+T+1)-1$ has a double zero there, fixing both the value and the derivative of $P_i$. Its leading coefficient is $L/c^4$. Hence the [graph is unique](SigmaQuarticAll.lean#L119). Even counting signed divisors in all three slots yields the bound above for the [whole list of outgoing graphs](SigmaQuarticAll.lean#L253).

The [strict order for quadratics](TURNING.md) applies to [each realized step](SigmaQuarticAll.lean#L277). Count the graphs from the list that strictly precede the current graph. This integer [increases at every transition](SigmaQuarticAll.lean#L332), including a final transition whose destination may be outside the list.

## From polynomial identities to actual rows

Here the primes exceed $N$ and the states are at most $N^5$. The next results use a two-transition lifting hypothesis, called [BoundTwo](SigmaQuarticStepAll.lean), on windows of $N$ inputs. It allows $B$ candidate paths and $B$ exceptional inputs per window.

* [Five inputs](SigmaQuarticLiftAll.lean#L327) for one candidate suffice to make its factors primitive and integral when the state has nonzero reduction at every prime exceeding $N$. For an integral row with nonconstant base and $0<|L|<N^2$, the base has leading coefficient of absolute value below $N$. Its successor [has nonzero reduction](SigmaQuarticLiftAll.lean#L148), since the product of a polynomial with a nonconstant polynomial cannot equal one.
* At the very first row the state may lack this reduction property. A [constant squared prime](SigmaQuarticLiftAll.lean#L381) would force its square to divide the leading coefficient. A [constant cofactor](SigmaQuarticLiftAll.lean#L411) $p$ can occur, but then the base is an integral quadratic and the new leading coefficient is $(p+1)L/p$. The [first jump](SigmaQuarticLiftAll.lean#L508) thus has only divisor-many choices. Five samples of the initial three rows put the second row [on the list](SigmaQuarticLiftAll.lean#L566) when $2|L|<N^2$.
* With $N\le M^4$, at most [20 times $M$ windows](SigmaQuarticWindowsAll.lean#L140) suffice for each integral quartic. The proof uses the product over the complex roots. For $|L|\le D^2$, [reduce the intercept](SigmaQuarticWindowsAll.lean#L290) of the linear coordinate modulo its slope to get a list of representatives. Recentring preserves the normalized graph and its height.
* Set $C=16\tau(|L|^2)^3$. For $N\ge2$, $M,D>0$ and $0<|L|<N^2$, there is [one exceptional set](SigmaQuarticStepAll.lean#L316) of at most $C^2(3D)(20M)(5B)$ exact prime pairs for that $L$. Outside this set each listed row with three available transitions has a successor on the same list at strictly greater height. This uses only two transitions of lifting starting at the successor. [Induction on the actual run](SigmaQuarticStepAll.lean#L377) forces a hit after at most $C+1$ steps when the required tail is available.

## Verification and scope

The [eighteen-module check](check-quarticstep.py) uses Mathlib on [Lean 4.33.1](checks/quarticstep-4.33.1.log) and [Lean 4.34.1](checks/quarticstep-4.34.1.log). The [full replay](checks/replay-quarticstep.log) includes 916 OAI modules and 69 applications. The divisor bound itself needs no lifting assumption. None of these statements supplies a quartic mark on every prime run or proves termination.
