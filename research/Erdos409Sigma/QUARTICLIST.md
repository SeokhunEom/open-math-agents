# One quartic mark and a uniform saving

Fix a positive integer $k$. For all sufficiently large $N$, take any $K$ with $K^k\ge N$ and any set of at most $N^{1/400}$ rational quartics. There is a [common list of exact prime pairs](SigmaQuarticListAll.lean#L332) of size at most $N^{399/400}$. There is also a [list of signed differences](SigmaQuarticListAll.lean#L341) of at most this size.

Consider a run of prime pairs $(q_i,a_i)$ above $N$ with $x_i=a_iq_i^2\le N^5$ and $x_{i+1}+1=(a_i+1)(q_i^2+q_i+1)$. Suppose a single $x_j$ equals $P(t)$ for some quartic from the set and a natural $t\le N^6$. If $K+3$ transitions remain, one of the rows with $j\le i< j+K+3$ belongs to the pair list. For the signed list the hit is $(q_{i+1}-q_i,a_{i+1}-a_i)$ in the same interval. Only the initial state value is marked. The exponent $399/400$ is independent of $k$.

## Ordering the choices

For one quartic $P$, we first need exceptional pairs independent of the avoiding inputs. Set $B=\lfloor N^{1/100}\rfloor$.

* The finite set of all natural inputs up to $N^6$ giving integral values has a common denominator $D\le N^{60}$ for $P$ by interpolation, provided it has at least five members. The smaller case is immediate. In [lattice extraction](SigmaLeadChoicesAll.lean#L55), taking least common multiples ensures the final step $v$ divides $D$. Thus the candidates for the new leading coefficient $L=v^4\operatorname{lc}(P)$ can be [fixed before the exceptional pairs](SigmaLeadChoicesAll.lean#L371). There are at most $B$ choices for large $N$.
* If more than $N^{99/100}$ inputs have runs avoiding the chosen pairs at times $1$ through $K$, rescale on a single progression. The resulting integral quartic has $0<|L|^{100}<N^{105}$ and more than $\sqrt N$ retained inputs. Its first transition either keeps $L$ or gives $L'=(p+1)L/p$ for a prime $p$ dividing $L$. The possible $L'$ number at most $B^2$, with $|L'|\le 2|L|\le B^{110}<N^2$.
* Apply the [quartic extension and height bounds](QUARTICSTEP.md) with window count parameter $B^{26}$ and slope bound $B^{55}$. For each $L'$ the exceptional list costs at most $B^{85}$ pairs. The bound $C=16\tau(|L'|^2)^3$ satisfies $C^{2k}\le N$ eventually, so $C<K$. Taking [both unions](SigmaQuarticBudgetAll.lean#L336) costs at most $B^{88}$ pairs. Avoidance forces at most $20 B^{26}(5B)\le\sqrt N$ retained inputs, a contradiction.
* The [two-transition lifting supply](SigmaQuarticListAll.lean#L57) follows from the continuation theorem. This proves the [avoiding-input estimate](SigmaQuarticListAll.lean#L74) for all eligible lengths with the same exceptional pairs. For one length add the initial pairs of the remaining runs, using uniqueness of the prime pair from the value of $x_j$. This [single-polynomial list](SigmaQuarticListAll.lean#L162) has at most $N^{199/200}$ entries. Union over the family and map each realized pair to its unique outgoing difference.

## Mixed degrees and scope

For $k\ge328$ and $K^k\ge N^{130}$, combining with the [quintic theorem](STATELIST.md) gives a [mixed list](SigmaQuarticListAll.lean#L443) with exponents $1/(152k)$ for the family and $1-1/(152k)$ for its list. This includes [graphs](SigmaQuarticListAll.lean#L454) of the forms $a=P_2(q)$, $a=P_3(q)$ and $q=P_2(a)$ for polynomials of the indicated exact degrees. The argument imposes no residue condition. It does not establish the presence of any such mark, nor does it provide a fixed length independent of $N$.

The [standalone check](check-quarticlist.py) replays twenty Mathlib modules through the conditional quartic bound on [Lean 4.33.1](checks/quarticlist-4.33.1.log) and [4.34.1](checks/quarticlist-4.34.1.log). The [full replay](checks/replay-quarticlist.log) includes the continuation step and the final statements, with 916 OAI modules and 72 applications.
