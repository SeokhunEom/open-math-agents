# Avoiding fixed surfaces in three prime coordinates

## Statement

Fix a positive integer $C$ and a nonzero polynomial $P\in\mathbb Q[Q,A,R]$. Consider any finite [prime chain](SigmaSieveAll.lean#L1614) at level $N$. Its states have the form $a_iq_i^2\le N^5$ with distinct primes $a_i,q_i>N$, $a_i\equiv1\bmod 12$ and $q_i\equiv2\bmod 3$. Write $\Phi(Q)=Q^2+Q+1$. Consecutive states satisfy

$$a_{i+1}q_{i+1}^2+1=(a_i+1)\Phi(q_i).$$

Count positions $i$ with at least two more transitions available, with $q_i,a_i,q_{i+1},a_{i+1}\le CN$, and with $P(q_i,a_i,q_{i+1})=0$. The [count is $o(N)$ uniformly in the chain and its length](SigmaTripleDensityAll.lean#L156). More precisely, for every natural number $k$ all sufficiently large $N$ satisfy $k\cdot\mathrm{count}<N$.

In Lean the variables indexed by $\mathrm{inl}(\mathrm{true})$, $\mathrm{inl}(\mathrm{false})$, $\mathrm{inr}(())$ represent $Q,A,R$ respectively. The threshold depends on $k,C,P$. This result supplies neither a power saving nor a bound for surfaces varying with $N$.

## From two derivatives to one Jacobian

Suppose a positive proportion survives along an unbounded set of scales. [Sampling](SATURATION.md) gives a rational ultraproduct in which $q,a$ are diffuse, and repeated values occur in both orientations in each large set. Use $q,a,r,b$ for the first two pairs. We have

$$br^2+1=(a+1)\Phi(q).$$

By [genericity](BRACKETBOUND.md), $q,a$ are algebraically independent over the field $H$ of sequences of subpower height in the multiplicative convention. Let $P_q,P_a$ be commuting partial derivatives over $H$ dual to these two variables. Let $K$ be the relative algebraic closure of $\mathbb Q(q,a)$ in the ultraproduct. Assume $r\in K$, so $b\in K$ as well. Write $S$ for the light elements of $K$. Their denominators are subpower and their logarithmic heights are at most $\log N+o(\log N)$.

1. Both $D_q=rP_q$ and $D_a=rP_a$ [preserve $S$](SigmaTwoPartialsAll.lean#L220). The slopes for the shared-coordinate theorem are $(a+1)(2q+1)$ and $\Phi(q)$. The latter is a unit modulo $r$ by the displayed transition. For the former, if $r$ divides $2q+1$, the identity $4br^2=(a+1)(2q+1)^2+3a-1$ forces $r^2$ to divide $3a-1$. This fails at large scales.

2. Put $J(x,y)=r(P_q x\,P_a y-P_a x\,P_q y)$. For $x,y\in S$ we must remove a factor of $r$ from the determinant of normalized derivatives. Call an element regular if it has subpower denominator. Then $rJ(x,y)$ is regular. Also $J(r,x)=[D_q,D_a]x$ is regular by the first step. The [minor identity](SigmaJacobianClosureAll.lean#L34)

$$D_a r\, J(x,y)=D_a x\,J(r,y)-D_a y\,J(r,x)$$

gives regularity of a second multiple. Differentiating the transition gives $rD_a b+2bD_a r=\Phi(q)$, hence

$$1=r\big((a+1)D_a b-br\big)+2b(a+1)D_a r.$$

The coefficients are regular. This [cancels the remaining factor](SigmaJacobianClosureAll.lean#L199) without estimating the denominator of $1/r$.

3. At the real place the two products in $rJ$ are at most $N^{2+o(1)}$ in absolute value. Since $r>N$ and $J$ is regular, [the height bound](SigmaJacobianClosureAll.lean#L145) makes $J(x,y)$ light. It also belongs to $K$.

4. The $H$-linear span of $S$ has finite dimension by the [denominator theorem](SigmaDenominatorsAll.lean#L263). Closure of $S$ under $J$ now contradicts the earlier spectral obstruction. Thus $r$ is transcendental over $\mathbb Q(q,a)$ and [the triple is algebraically independent over the rationals](SigmaJacobianClosureAll.lean#L356). [Polynomial evaluation](SigmaTripleDensityAll.lean#L28) contradicts the sampled relation, and [uniform selection](SigmaTripleDensityAll.lean#L88) proves the counting theorem.

The proof leaves the case of three independent coordinates open. It uses the OAI relative Jacobian theorem through the shared-coordinate bound. [Full kernel replay](checks/replay-tripledensity.log) covers 916 OAI modules and 110 applications on Lean 4.34.1. See the [reproduction instructions](README.md).
