# A logarithmic list of equations for four transitions

Let $X_i=a_iq_i^2$ with $a_i,q_i$ distinct primes above $N$, $a_i\equiv 1\bmod 12$, $q_i\equiv 2\bmod 3$ and $X_i\le N^5$. A chain of length $m$ satisfies

$$X_{i+1}+1=(a_i+1)(q_i^2+q_i+1) \quad (0\le i<m),$$

with the prime and height conditions at all indices $0,\ldots,m$. Its record is $(X_0,q_0,\ldots,q_{m-1})$.

## The uniform conclusion

[**SigmaSaving.common_four**](SigmaSavingUniform.lean) proves the following result. There are absolute integers $K,d,L$ with $K,L>0$ such that for all sufficiently large $N$, there exist

* a set $E$ of initial states with $|E|^{K+1}<N^K$,
* a family $V$ of at most $L(\lfloor\log_2(N^5+1)\rfloor+1)$ nonzero rational polynomials in five variables, each of degree at most $d$ in each variable.

For **every** chain of length four at that level, either $X_0\in E$ or

$$P(X_0,q_0,q_1,q_2,q_3)=0\quad\text{for some }P\in V.$$

The same $E,V$ work across all chains at that level, even if paths merge. Neither the coefficients nor the exceptional states are required to be fixed as $N$ varies. The [earlier short-window result](NEAR.md) covers every record with $N^{1/h}$ equations for arbitrary fixed $h$, and gives a single equation on a short segment of one chain. Here we obtain a logarithmic list shared by all chains after allowing a power-saving number of exceptional initial states. Counting the records on the remaining hypersurfaces is open. This does not establish a sublinear bound for the number of all records or solve the termination question.

## Other lengths and heights

[**SigmaSaving.uniform**](SigmaSavingUniform.lean) works for any fixed $m,D\ge 1$ on records satisfying the strict margin

$$N X_0^D\le \left(N\prod_{j=0}^{m}q_j\right)^D.$$

The constants may depend on $m,D$. In particular $X_0\le N^{m+2-1/D}$ suffices by [range_margin](SigmaSavingRange.lean). Take $m=4,D=1$ at the original cap. For three transitions one can take any fixed exponent below five, and for two any fixed exponent below four.

[**SigmaSaving.concentration**](SigmaSavingConcentration.lean) works with weaker input hypotheses, using just the prime transitions of [SigmaRank.Run](SigmaRankAll.lean). Every set of distinct records with the stated margin and cardinality at least $N^{K/(K+1)}$ has a positive proportion on a single bounded-degree hypersurface. The proof allows the polynomial to be chosen after the set. [Repeated removal](SigmaPeelLog.lean) takes at most a constant times $1+\log_2|S|$ equations on a set $S$ until the exceptional set drops below threshold. Prime factorization [determines the record](SigmaSavingRepresentatives.lean) from $X_0$, so we can apply removal to representatives of all admissible initial states.

## Where the extra power comes from

Assume the concentration assertion fails. Apply [affine selection](HASH.md) with exponent $2D$ and distinguished coordinate $X_0$. At arbitrarily large levels it yields a nonempty subfamily, a modulus $Q\le N$ with $Q^{2D+1}\ge N^{2D}$, and a common equation

$$Qz=B+X_0+\sum_{j<m} c_jq_j,\qquad 0\le B,c_j<Q.$$

The subfamily can be chosen so that every nonzero rational polynomial up to a growing degree vanishes on at most half its records. The large-set threshold in affine selection is independent of the requested output degree.

Pass to an ultrafilter and take a maximal algebraically independent subset $s$ of the shared positive parameters $Q,B+1,c_j+1$. [Polynomial avoidance](SigmaPickAvoid.lean) and [iteration](SigmaPickCopies.lean) select any fixed number of records whose coordinates are jointly algebraically independent with $s$.

For one selected row, replacing $X_0$ by $z$ has derivative $1/Q$ in the initial-state direction. The other inputs of its affine equation are fixed in that direction. At primes dividing $Q$ use this substitution and keep the raw input primes, which are units there. At the other finite places keep $X_0$ and use the existing transition charts. The [chronological order](SigmaSavingFlow.lean) gives triangular derivative matrices on the prime coordinates. The common rational normalization of the determinant per row is

$$Qq_0\prod_{j<m} q_jq_{j+1}.$$

Its finite and infinite contributions cancel by the product formula. The [relative Jacobian estimate](SigmaSavingBound.lean) then gives, for each fixed positive $\varepsilon$, along the ultrafilter,

$$\sum_{\rm rows}\log\frac{Q\prod_{j=0}^m q_j}{X_0}-\sum_{t\in s}\log t
\le C+\varepsilon\log N.$$

The margin and the bound on $Q$ give at least $(\log N)/(2D)$ [per row](SigmaSavingGain.lean), while each shared parameter costs at most $\log N$ once. Taking $2D(|s|+1)$ rows and $\varepsilon=1/2$ gives a [contradiction](SigmaSavingIndependent.lean) for unbounded levels.

The Lean sources use the same Lean 4.34.1 and pinned OAI dependencies as the other research modules here. See the [replay instructions](README.md) and [complete verification log](checks/replay-saving.log).
