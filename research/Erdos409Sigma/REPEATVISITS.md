# Nearby visits without residue restrictions

Let $\Phi(t)=t^2+t+1$. Consider runs of primes $Q_i,A_i>N$ with $X_i=A_i Q_i^2\le N^5$ and $X_{i+1}+1=(A_i+1)\Phi(Q_i)$. The primes in a row may coincide. There is no restriction on their residues or the length of a run. All bounds hold for sufficiently large $N$.

## Observations across runs

* With three transitions, prescribing $Q_0,Q_1$ leaves at most $N^{1/H}$ starting pairs for any fixed positive integer $H$. The threshold may depend on $H$. See [adjacent](SigmaCollisionAll.lean#L392).
* With four transitions, prescribing $Q_0,Q_2$ leaves at most $N^{95/96}$ starting pairs. [This removes the coprimality assumption](SigmaSkippingAll.lean#L197) in the [earlier bound](SEPARATED.md). When $Q_2\mid\Phi(Q_0)$, it even suffices to prescribe $Q_0$ alone for a [bound of $N^{7/8}$](SigmaSkippingAll.lean#L172) after three transitions.
* Prescribe at most $N^{1/192}$ pairs $(Q_i,Q_{i+2})$. A [common list of signed differences](SigmaSkippingAll.lean#L252) of cardinality at most $N^{191/192}$ covers $(Q_{i+1}-Q_i,A_{i+1}-A_i)$ for every match with at least four transitions remaining.

## Visits in one run

Call a time marked if $(Q_i,A_i)$ lies on a member of a family of nonzero integer plane equations of bounded degree in each variable. Both the equations and their coefficients may vary with $N$. Count indices $i$ that are marked and have a second mark at $i+1$ or $i+2$, possibly on a different curve. The second mark must be inside the run.

* For at most $N^{1/802560}$ equations the [number of these indices](SigmaRepeatVisitsAll.lean#L216) is at most $N^{1-1/6420480}$. There is also a [combined count](SigmaRepeatVisitsAll.lean#L163) that includes the [earlier single visits](RETURNS.md).
* When a mark means $Q_i\in V$, the [bound](SigmaRepeatVisitsAll.lean#L232) improves to $N^{767/768}$ with $|V|\le N^{1/384}$.

These estimates do not force an arbitrary run to have any mark. The fixed-length hitting problem and the original termination problem remain open.

## Adjacent bases

Write the first four rows as $(q,a),(r,b),(z,c),(s,w)$. For prescribed $q,r$ the first step determines $a$ modulo $r^2$ because $r\nmid\Phi(q)$. Index the possible $a$ by $a_{\min}+r^2 j$ with $0\le j\le N$. The third state $X_2$ is affine in $j$ with step $U=\Phi(q)\Phi(r)$. At least two indices imply $U\le N^5$.

Consider any such affine family. Values with a large prime square factor prime to $U$ cost only $N^{o(1)}$ indices by the [progression theorem](PROGRESSION.md). A prime above $N$ dividing $U$ exactly once accounts for at most one index, since two indices would be congruent modulo that prime. See [the split](SigmaDebtAll.lean#L154). Hence it remains to consider $z^2\mid U$. Since $z$ is coprime to $\Phi(r)$, we have $z^2\mid\Phi(q)$. Two distinct such bases are [impossible](SigmaDebtAll.lean#L34) because their squares and $\Phi(r)$ would together exceed $N^5$.

For the single surviving base the fourth state is again affine, now with step $U'=U\Phi(z)/z^2$. The same argument leaves only $s^2\mid U'$. Here $s$ is coprime to $\Phi(z)$, and $\Phi(q)/z^2\le N$ since $z^2\Phi(r)\ge N^4$ and $U\le N^5$. Therefore $s^2\mid\Phi(r)$.

### Why two successive cancellations cannot occur

The first two transitions and $z^2\mid\Phi(q)$ imply

$$ z^2\mid G(r),\qquad G(T)=(T^2-1)\Phi(T)-T^2. $$

Indeed $G(r)=r^2X_2-\Phi(r)(X_1+1)$. Thus $(zs)^2$ divides the fixed sextic $P(r)=G(r)\Phi(r)$. An [integral identity](SigmaCollisionAll.lean#L99) gives $993$ as a polynomial combination of $P(T)$ and $TP'(T)$. All primes above $993$ dividing $P(r)$ are therefore prime to $rP'(r)$. The [parameter-free estimate](SigmaCollisionAll.lean#L28) from the logarithmic Jacobian sieve excludes such a square if its root is at least $Br$ and $B\le r\le B^{12}$ for large $B$. These inequalities hold with $B=\lfloor\sqrt N\rfloor$, since $r^2\le N^3$ and $zs>N^2$. This [excludes the last class](SigmaCollisionAll.lean#L231).

A [second proof with a logarithmic length](SigmaDebtAll.lean#L464) needs only the progression estimate. Each surviving prime above $3$ divides a product of cyclotomic factors, so is $1\bmod3$. Each forced step introduces an extra factor of $3$ into the next affine step. After $\lfloor\log_3(N^5)\rfloor+1$ such steps the step exceeds the box. [Adding the costs](SigmaDebtAll.lean#L267) of the discarded indices still gives a subpower bound.

## Bases at distance two

The [coprime case](SEPARATED.md) uses a simultaneous estimate at two disjoint sets of primes. Suppose instead that $z\mid\Phi(q)$. Reduce the elimination identity modulo $z$ to see that $r$ belongs to the [at most four roots of $G$](SigmaSkippingAll.lean#L19) and that $b\equiv-r^{-2}\bmod z$. Take $B^{24}\le N\le B^{25}$. The smaller of $r,b$ is at most $B^{42}$, so [at most $8(B^{18}+1)$ values](SigmaSkippingAll.lean#L66) need be considered. For prescribed $r$ invoke the adjacent-base theorem, and for prescribed $b$ use the earlier estimate with $q,b$ fixed. Taking the union over all $z$ dividing $\Phi(q)$ gives the stated stronger bound.

## Counting indices

The [plane visit estimate](FIBRES.md) supplies a small exceptional list $V$ of minima. Visits off this list have a power saving, as do all marks with $A_i\le Q_i$ by [the one-visit estimate](RETURNS.md). Thus two remaining marks close together have both bases in $V$. Applying the two observation bounds to $V\times V$ gives a short list of starts. Strict increase makes each state occur at most once. [Charging an index](SigmaRepeatVisitsAll.lean#L84) to one of these sets, or to the end of the run when fewer than four steps remain, loses at most a constant factor.

## Verification

The [full replay](checks/replay-repeatvisits.log) covers 916 OAI modules and 93 applications on Lean 4.34.1. See [reproduction](README.md#reproduction).
