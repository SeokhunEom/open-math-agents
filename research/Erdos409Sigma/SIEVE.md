# One exact prime and one approximation

Write a state in the quintic box as $X=aq^2$, and the next one as $Y=br^2$. We assume

$$X,Y\le N^5,\qquad Y+1=(a+1)(q^2+q+1),$$

with all four primes greater than $N$. For fixed $z,t\ge 0$, impose the observations

$$\min(q,a)=z,\qquad |\max(q,a)-t|\le r.$$

For every fixed positive integer $h$, [at most $N^{1/h}$ pairs](SigmaSieveAll.lean#L1552) $(q,a)$ are possible for all sufficiently large $N$. The threshold is independent of $z,t$. The observer does not need to specify $r$, which may vary from candidate to candidate, or which of $q,a$ is the minimum. This inverse estimate uses just one transition and requires no residue conditions.

## Consequence for the common list problem

The [equivalence](SigmaSieveAll.lean#L1750) identifies H1 in [PR 288062](https://github.com/lefttosolve2/open-math-agents/pull/288062) with the following statement.

There exist a length $L>0$ and an integer $d\ge 0$ such that, for each sufficiently large $N$, one list of pairs $(z,t)$ with size raised to $d+1$ at most $N^d$ meets every [admissible chain](SigmaSieveAll.lean#L1614) of $L$ transitions. A hit means that the two displayed observations hold on some edge, including possibly the final one. The admissibility conditions here include the residue restrictions of the original reduction.

First, [exact pairs](SigmaSieveAll.lean#L1666) give an equivalent problem. A list of triples of minima gives a list of exact pairs by the [two-observation estimate](PROGRESSION.md). Each exact pair determines the next row by prime factorization, so it gives the two consecutive minima in the other direction. The [transfer lemma](SigmaSieveAll.lean#L1712) now applies. Encode an exact pair by the two ordered values $(\min,\max)$. Conversely, expand each approximate record to its inverse list with $h=2(d+1)$. Taking their union replaces $d$ by $2d+1$.

The existence of a common list and the three steps R1.H2, R2.H1 and R2.H2 remain open.

## A uniform polynomial estimate

Fix $P\in\mathbb Z[V_1,\ldots,V_s,X]$ and nonnegative integer $m$. The positive parameters $v_j$ can vary with $N$ and are at most $N^m$. In any interval $[t,t+N]$, consider positive integers $x\le N^m$ with $P(v,x)\ne 0$ and

$$p>N,\quad p^2\mid P(v,x),\quad p\nmid P_X(v,x)$$

for some prime $p$ depending on $x$. For every fixed positive integer $h$, the [number of inputs raised to $h$](SigmaSieveAll.lean#L1074) is at most $N$ for all sufficiently large $N$.

### Short intervals

We first prove a [uniform constant bound](SigmaSieveAll.lean#L853). Replace $N$ by a scale $B$, keep the size bounds $v_j,x\le B^m$, and allow any positive integer $r\ge Bx$ with $r^2\mid P(v,x)$ and $\gcd(r,xP_X(v,x))=1$. Both $P$ and its derivative must be nonzero at the given input.

* If no constant bound exists, let $B$ and the sizes of the sets of marked inputs tend to infinity. [Choose $k=ms+1$ inputs successively](SigmaSieveAll.lean#L802) so that each avoids any fixed finite set of polynomial equations over the parameters and previous inputs. Each nonzero specialization rules out at most as many roots as its degree. Along a nonprincipal ultrafilter, exhaust all such rational polynomials. The new logarithmic differentials extend a basis from the parameters.
* Write $y_i=P(v,x_i)$ and $s_i=P_X(v,x_i)$. At each finite place choose $y_i$ in place of $x_i$ exactly when the corresponding prime divides $r_i$. The [logarithmic Jacobian](SigmaSieveAll.lean#L425) is block triangular. The changed columns have diagonal entries $x_i s_i/y_i$. Since $x_i s_i$ is a unit at a selected prime, these entries give [at least the orders of $r_i^2$](SigmaSieveAll.lean#L49). At infinity retain all the inputs. Every prime incurring a support cost divides

$$D=\prod_j v_j\prod_i x_i\prod_i r_i.$$

* The [relative Jacobian bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean) of OpenAI Math gives, for every $\varepsilon>0$, the [upper estimate](SigmaSieveAll.lean#L669) along the ultrafilter

$$\log\prod_i r_i^2-\log\operatorname{rad}(D)\le\varepsilon\log B.$$

* The parameters are charged once. Since $\prod_j v_j\le B^{ms}$ and $\prod_i r_i\ge B^{ms+1}\prod_i x_i$, we have [the opposite bound](SigmaSieveAll.lean#L737) $\prod_i r_i^2\ge B D$. Taking $\varepsilon=1/2$ gives a contradiction.

For the original interval let $B=\lfloor N^{1/(2h)}\rfloor$. Split the interval into $B$ pieces and [translate](SigmaSieveAll.lean#L1005) each nonempty piece by its first marked input. This input becomes an additional parameter. The positive differences $x'$ satisfy $Bx'\le N<p$, and all parameters are polynomially bounded in $B$. The constant bound gives $O(B)$ inputs in all.

## The two orientations and the exceptional derivative

Take $N\le M<r$. First count within a prescribed interval of length $M$ for the larger prime. When $q$ is fixed the polynomial is linear in $a$ and its slope is coprime to $r$. When $a$ is fixed use the quadratic in $q$. Since $r\nmid a+1$, failure of the derivative condition forces $r\mid 2q+1$. The identity

$$4br^2=(a+1)(2q+1)^2+3a-1$$

then gives $r^2\mid 3a-1$. There is [at most one exceptional input](SigmaSieveAll.lean#L1205) if $N>3$. Two distinct such primes would give $N^4<3a\le 3N^3$, and a single odd $r>M$ fixes $q$ modulo $r$. The polynomial estimate now gives the [subpower bound in both orientations](SigmaSieveAll.lean#L1351).

Finally split $N<r\le N^2$ by [dyadic scales](SigmaSieveAll.lean#L1420) $M=2^jN<r\le 2M$. For each scale the observation puts the larger prime in an interval of length at most $4M$ centered at $t$. There are at most $1+\lfloor\log_2 N\rfloor$ scales. Applying the estimates with larger fixed exponents absorbs this factor and the constant number of pieces.

## Verification

Follow the [reproduction instructions](README.md#reproduction) for Lean 4.34.1. The [axiom reports](checks/SigmaSieveAll.axioms.txt) and [kernel replay](checks/replay-sieve.log) cover the new argument. The catalog reduction itself does not import these additional modules.
