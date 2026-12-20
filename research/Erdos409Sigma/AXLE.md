# Small hitting sets from equations on consecutive square bases

For [Erdős 409, step R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2), let
$$
X_i=a_iq_i^2\le N^5,\qquad X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
Both $a_i$ and $q_i$ are primes greater than $N$, with $a_i\equiv1\bmod12$ and $q_i\equiv2\bmod3$. A segment of length $L$ has $L$ transitions. Its differences are $(q_{i+1}-q_i,a_{i+1}-a_i)$ on those transitions.

## The adjacent-base theorem

For each fixed $d$ there exists a length $L>0$ with the following property. For all sufficiently large $N$, choose **any** nonzero $P\in\mathbb Q[X,Y]$ of degree less than $d$ in each variable. Consider all length-$L$ segments of all prime chains satisfying
$$
P(q_i,q_{i+1})=0
$$
at each transition of the segment. A **single set of at most $N^{96/97}$ signed differences** hits every such segment. We can also hit the input pairs $(q_i,a_i)$ with the same bound. Both lists can depend on $N,P$. The length and scale threshold are uniform. The polynomial may be reducible and may have arbitrary coefficients, vertical components and horizontal components.

See [the pair theorem](SigmaAxlePaper.lean#L676) and [the difference theorem](SigmaAxlePaper.lean#L692). The Lean representation of $P$ is the matrix of coefficients of $X^iY^j$, $0\le i,j<d$.

The [list version](SigmaAxlePaper.lean#L741) allows up to $N^{1/194}$ such polynomials at a common scale. Each segment can choose its own member, used throughout that segment. The common difference set then has size at most $N^{193/194}$. In particular, [the target follows](SigmaAxlePaper.lean#L800) if for some fixed $d$ and every prescribed $L$ one can find a longer or equal fixed length $M$ and such lists covering at least one length-$L$ segment of every length-$M$ chain at each sufficiently large scale. **That existence statement is open.** The [five-coordinate result](FIVE.md) gives a different kind of equation.

## Proof

The key is to impose a condition on the bases alone and deduce common equations for actual prime pairs.

1. [Remove at most $2d$ exceptional values](SigmaAxlePaper.lean#L439) of the base. At every remaining value both specializations of $P$ are nonzero polynomials in the other variable. In a block $q_0,q_1,q_2,q_3$ with $q_1,q_2$ both regular, all four bases are algebraic over either middle base and the coefficients of $P$.

2. To avoid any coefficient-height assumption, work in the rational ultrapower. For each directed equation select [finitely many actual monomial evaluation rows](SigmaRungPaper.lean#L175) spanning all the rows. Over a field containing the anchors and a given input, [a linear map](SigmaRungPaper.lean#L134) sends one nonzero specialized coefficient to $1$. Applying it to the coefficient matrix preserves vanishing at the anchors. Their span gives vanishing at the desired row. Thus the output is algebraic over the smaller field. This [works in all four directions](SigmaAxlePaper.lean#L245) needed at the two middle bases.

3. If the pairs at index $k=1$ or $2$ escaped every bounded-degree curve, polynomial avoidance would give arbitrarily many independent copies of $(q_k,a_k)$ over an independent subset of the finite anchors. [Replace $a_k$ by $a_0$](SigmaAxlePaper.lean#L107) in all copies. The old coordinates are algebraic over the new ones by the prime transitions, so the dimension cannot drop. Now hold the anchors and $q_k$ fixed. The derivative of $a_3$ with respect to $a_0$ is
$$
\frac{\prod_{i=0}^2(q_i^2+q_i+1)}{q_1^2q_2^2q_3^2}.
$$
The denominator is coprime to the numerator since the three primes below the fraction bar are $2\bmod3$. It is at least $N a_0 q_k$ since $a_0\le N^3$ and $q_k\le N^2$. The [three-step arithmetic Jacobian argument](PINNED.md#shared-affine-lines) therefore [works with either middle base](SigmaAxlePaper.lean#L141). This contradiction yields [two bounded-degree plane curves](SigmaAxlePaper.lean#L376), one for each middle pair.

4. At the center of a four-transition block take the product of these two curves and the vertical lines at all exceptional bases. The [center lies on the product](SigmaAxlePaper.lean#L524) if either neighbor is regular. An exceptional center lies on it automatically. If both neighbors are exceptional, two bases separated by one row belong to a fixed set of at most $(2d)^2$ possible ordered pairs. [The separated-base estimate](SigmaSkippingAll.lean#L197) costs at most $N^{95/96}$ pairs for each choice.

5. On the remaining segments all internal centers lie on one common curve. Use [the moving-curve hitting theorem](ATLAS.md), which costs at most $N^{24/25}$ pairs. [Combining the two bounds](SigmaAxlePaper.lean#L586) gives $N^{96/97}$ for large $N$. Each input pair determines its successor uniquely when one exists.

## Three successive predictions

There is a different, stronger bound for nonzero specializations. On each window of three transitions assume that three polynomial equations predict the next three bases in order. Each can use every earlier base in that window, and after substituting these inputs each equation must be a nonzero polynomial in its output. Several possible outputs are allowed. A fixed finite number of triples of equations is available, with a fixed degree bound and no height bound. Each overlapping window can choose its triple independently.

[**SigmaRung.curve**](SigmaRungPaper.lean#L429) gives a common plane equation for the first pair under a given triple. Multiplication and the moving-curve bound then give a list of at most $N^{24/25}$ [pairs](SigmaRungPaper.lean#L474) or [differences](SigmaRungPaper.lean#L525) hitting every sufficiently long segment of this kind. The [one-step version](SigmaRungPaper.lean#L637) permits a different choice among finitely many plane equations at every step.

## A separate constraint on quartic paths

For four rational quadratic polynomials $P_i$ consider three identities in $t$,
$$
(P_i(t)+1)(t^2+t+1)-1=T_i(t)^2P_{i+1}(T_i(t)),\quad
T_i(t)=m_i(t-x_i)+x_{i+1},\quad m_i\ne0.
$$
Suppose $P_i(x_i)\ge3$ for $i=0,1,2$. Put $r_i=x_i-x_{i+1}/m_i$. Then [**SigmaInlet.three_shifts**](SigmaInletPaper.lean#L335) proves
$$
|r_0|<6\quad\text{or}\quad |r_1|<18\quad\text{or}\quad |r_2|<18.
$$
This uses the polynomial identities on the entire rational line. No bound on the slopes is needed.

## Verification

Use [the pinned checkouts](README.md#reproduction) and run

~~~sh
python3 -u check_axle.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 3
~~~

This selects 385 application modules and 916 external modules for Lean 4.34.1. The [manifest](axle.json) records SHA-256 digests and expected axiom reports for the three additions.
