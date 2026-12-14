# A Jacobian obstruction for diffuse prime pairs

Consider samples with scale $N\to\infty$ along an ultrafilter, first pair $(q,a)$ and next pair $(r,b)$. Write $\Phi(T)=T^2+T+1$. At both pairs the primes are in $(N,CN]$ for a fixed positive $C$. Assume

$$ br^2+1=(a+1)\Phi(q), \qquad cz^2+1=(b+1)\Phi(r) $$

with another pair of primes $(z,c)$ above $N$. The three states are at most $N^5$ and $3\nmid r$. These are the [window assumptions](SigmaBracketBoundAll.lean#L499). Say the first pair is [diffuse](SigmaGenericPairAll.lean#L109) if it avoids every prescribed sequence of sets of pairs of cardinality at most $N^{49/50}$. The set at each level can be arbitrary. Only the scale may be used to choose it.

Let $U$ be the ultraproduct of the rationals. Let $H$ be its subfield of elements of logarithmic height $o(\log N)$. For $x$ represented by reduced fractions $m/d$, $d>0$, the height here is $\log\max(|m|,d)$. Call $x$ [light](SigmaBracketBoundAll.lean#L280) if $\log d=o(\log N)$ and the height is at most $\log N + o(\log N)$ in the sense of upper bounds.

## The result

[Theorem](SigmaBracketBoundAll.lean#L505). The coordinates $q,a$ are algebraically independent over $H$. If $r$ is algebraic over $H(q,a)$, then there are two light elements $x,y$ algebraic over $H(q,a)$ for which

$$ r(\partial_q x\,\partial_a y-\partial_a x\,\partial_q y) $$

fails to be light. The partials are over $H$. They [exist](SigmaBracketBoundAll.lean#L330), and their values on these algebraic functions are [independent](SigmaBracketBoundAll.lean#L392) of how they are extended off the surface.

Thus proving the indicated denominator and size bounds for all such determinants would force a third independent coordinate. The theorem gives no bound on the determinant itself and does not exclude three independent coordinates.

## Why the span is finite

1. A [label](SigmaLookupAll.lean#L1109) can take at most $N^{1/100}$ prescribed values at scale $N$. Its [lookup field](SigmaLookupAll.lean#L975) $M$ consists of rational sequences whose entries, given the scale and label, come from lists of size $N^{o(1)}$. This contains $H$ by counting numerators and denominators. Entries of these lists may have arbitrary height.

2. The pair $q,a$ remains [algebraically independent](SigmaGenericPairAll.lean#L241) over $M$. For a fixed finite array of coefficients over $M$, at most $N^{1/50}$ possible rational arrays are needed, since the extra list sizes are subpower even in a fixed finite product. Clear denominators in each nonzero array. For each resulting curve the [two-step estimate](SigmaSlabAll.lean#L271) gives at most $N^{24/25}$ balanced inputs, and $q,a\le CN$ ensures the required cube bounds for large $N$. Their union has at most $N^{49/50}$ inputs, contradicting diffuseness if the relation holds. This works for all arrays of monomials of bounded bidegree.

3. Linear independence over $H$ of elements algebraic over $H(q,a)$ therefore [persists over $M$](SigmaLookupAll.lean#L1030). Here one uses algebraic disjointness and the fact that $H$ is relatively algebraically closed in $U$, from the rational root height bound.

4. Take a set of light elements algebraic both over $H(q,a)$ and over a fixed finitely generated extension of $\mathbb Q$ of transcendence degree at most $d$. Choose any $R$ of them. Multiplying by one [common denominator](SigmaDenominatorsAll.lean#L218) gives integer representatives of magnitude at most $N^2$. The rescaling adds at most [one differential direction](SigmaLookupAll.lean#L1207). Any $d+2$ coordinates of the rescaled list are algebraically dependent over $\mathbb Q$. Taking a product over the finitely many ordered choices gives [one polynomial](SigmaLookupAll.lean#L1261).

5. The [linear subspace cover](SigmaLookupAll.lean#L721) now gives at most $N^{1/100}$ subspaces, each of dimension below $R=\operatorname{limit}(d+2,100,2)$. Index the chosen subspace by the label. A nonzero [relation](SigmaLookupAll.lean#L1169) on it gives a linear dependence over $M$, which also holds before rescaling. Step 3 gives a dependence over $H$. This proves [finite-dimensionality](SigmaDenominatorsAll.lean#L263).

## From finite dimension to the obstruction

When $r$ is algebraic, choose [finitely many](SigmaBracketBoundAll.lean#L163) constants in $H$ witnessing this. Work with the relative algebraic closure in $U$ of the field generated over $\mathbb Q$ by those constants and $q,a$. It also contains $b$. Both partials [preserve this field](SigmaBracketBoundAll.lean#L177). One proof uses commutators with derivations vanishing on the generators.

The light elements in this field have finite-dimensional span $V$ by the argument above. If the proposed bound held, this span would be stable under the displayed bracket. The [weighted Jacobian theorem](SigmaJacobianPlaneAll.lean#L347) forces $1/r$ or $1/b$ into $H[V]$. It applies over any characteristic-zero field. It lifts commuting derivations to an algebraic closure, applies the earlier [spectral argument](SPECTRUM.md) and [descends the inverse](SigmaJacobianPlaneAll.lean#L261) by integrality.

But the elements with subpower denominator form a [subalgebra](SigmaDenominatorsAll.lean#L71) containing $V$. Neither inverse belongs to it since $r,b>N$. This proves the [contradiction](SigmaBracketBoundAll.lean#L285).

## Reproduction

The five modules are included in the [combined replay](checks/replay-bracketbound.log) on Lean 4.34.1. See the [main instructions](README.md). The algebraic module SigmaJacobianPlaneAll also compiled and replayed separately on Lean 4.33.1. To import the point-counting module without duplicate declarations, SigmaLookupAll includes the sections of SigmaLinearAll through its cover theorem that are absent from the standalone SigmaArcAll. The lookup argument starts [here](SigmaLookupAll.lean#L762).
