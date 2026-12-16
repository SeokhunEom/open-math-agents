# Growth to the power 28/9 up to a logarithm

Let $x_0=n>1$ and $x_{i+1}=\sigma(x_i)-1$. Suppose every unitary divisor of every $x_i$ is congruent to $0,1,4$ or $9$ modulo 12. The following results concern the case in which no $x_i$ is squarefree, exactly the counterexample hypothesis for [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

[**SigmaTrackGrowth.orbit**](SigmaTrackGrowthOrbit.lean) gives a positive integer $K$ independent of the starting value such that
$$
j^{28} < \big(K(1+\lfloor \log_2(j^5)\rfloor)\big)^{28} x_j^9
$$
for every $j\ge 1$. The Lean version includes zero using the natural-number logarithm. [**SigmaTrackGrowth.eventual**](SigmaTrackGrowthOrbit.lean) gives the following consequence for each integer $d>0$, uniformly for all sufficiently large $j$
$$
j^{28d-1}<x_j^{9d}.
$$
For example $d=2$ gives $x_j>j^{55/18}$. This supplies every fixed exponent below $28/9$. No upper bound precluding these orbits has been established here.

## A finite theorem in primes

[**SigmaTrack.hitting**](SigmaTrackHitting.lean) gives absolute positive integers $C,k$. For each sufficiently large $N$ there is a set $V_N$ of at most $N^{k/(k+1)}$ integers. Let
$$
M\ge C(1+\lfloor\log_2(N^5)\rfloor),\quad L=4M+4.
$$
Consider any sequences $a_i,q_i$ for $0\le i\le L$ satisfying

* $a_i,q_i$ are distinct primes in $(N,N^{10/9}]$, with $a_i\equiv1\bmod 12$ and $q_i\equiv2\bmod 3$,
* $X_i=a_iq_i^2\le N^5$,
* $X_{i+1}+1=(a_i+1)(q_i^2+q_i+1)$ at every transition.

Then some $X_i$ belongs to $V_N$. One set works for every allowed length. The position of a hit may depend on the chain.

## Proof outline

1. If the assertion fails, [an ultrafilter](SigmaTrackObstruction.lean) gives chains longer than any fixed multiple of the logarithm. The state at **each choice of position**, including positions depending on the sample, avoids every prescribed list with a power saving.
2. Center the chains at any point of a middle interval. The two-sided sequence in the ultrapower satisfies the [rank bound](SigmaWidePathRank.lean) and [finite type criterion](SigmaWidePathPath.lean). The [constant lists](CONSTANT.md) are essential here. Their entries can vary with $N$ and [lift to polynomials](SigmaWidePathLift.lean) over a larger field than the constants used in the differential equations.
3. Apply [DYNAMICS](DYNAMICS.md) at the left endpoint of the middle interval. Read the resulting common linear recurrence back on rational samples. A [first failure](SigmaTrackFailure.lean) would have to be an unbounded distance to the right. Center the very same samples there. The continuation theorem transports the original coefficients from negative offsets to zero. Thus [the recurrence holds](SigmaTrackRecurrence.lean) throughout the middle interval. This contradicts the [logarithmic length bound](SigmaTrackLogarithmic.lean).
4. For an orbit, a [slow block](SigmaTrackGrowthHit.lean) below $x_j^9\le N^{28}$ gives a chain of this form. Disjoint slow blocks use distinct exceptional states by strict increase. Summing the gains on the other blocks gives [a factor of 256](SigmaTrackGrowthBlock.lean), enough for [descent](SigmaTrackGrowthLower.lean) with a fourfold reduction of the index.

This result does not bound the number of starting states of a fixed-length chain in the entire quintic range. It leaves the termination problem open.
