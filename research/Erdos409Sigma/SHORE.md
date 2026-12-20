# Predicting only the next square base bounds the length

Consider the [Erdős 409 prime chains](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2) with $L$ transitions
$$
X_i=a_iq_i^2\le N^5,\qquad X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
Both $a_i$ and $q_i$ are primes greater than $N$, with $a_i\equiv1\bmod12$ and $q_i\equiv2\bmod3$.

## Result

[**SigmaShore.affine**](SigmaShorePaper.lean#L660) proves that for each $j$ there is a bound $B(j)$ such that $L\le B(j)$ whenever some $j$ affine functions over a field of characteristic zero satisfy
$$
\forall i<L,\quad q_{i+1}=m_tq_i+b_t\quad\text{for some }t\in\{1,\ldots,j\}.
$$
The field and the list may be chosen after seeing the segment. Slopes can vanish, coefficients have no height bound, and the choice of $t$ can change at every step. There is no prediction hypothesis on the cofactors $a_i$. The proof gives no numerical value for $B(j)$.

In particular, [the number of distinct signed base gaps](SigmaShorePaper.lean#L674) must grow without bound as the length grows. The full hitting-set problem asks for a small common list of **pairs** of signed gaps meeting all sufficiently long chains. That question remains open.

## Proof

1. [Pass to a recurrent sample](SigmaQuayPaper.lean#L439) of arbitrarily long paths, first projecting the coefficients to the rationals. Work in an ordered ultrapower $K$ of the rationals with the subfield $F$ of classes represented by shift-invariant sequences. A base has finitely many possible pairs of successors. [Three consecutive bases](SigmaQuayPaper.lean#L141) determine the cofactor, and the states strictly increase. Thus no base is visited infinitely often. Recurrence makes each base transcendental over $F$. The [three-step prediction theorem](SigmaRungPaper.lean#L429) produces a common nonzero polynomial for all the cofactors over $F(T)$, interpreting $T$ at time $i$ as $q_i$.
2. [Eliminate algebraic degree above one](SigmaRailPaper.lean#L402). Minimal polynomials come from a finite set and their degrees cannot decrease. For a monic irreducible polynomial of degree $e>1$, evaluate at the mean of its roots to obtain a nonzero rational function. Under a link of equal degrees this value is multiplied, after affine pullback, by
$$
\left(\frac{T^2+T+1}{(mT+b)^2}\right)^e.
$$
Count zeros minus poles in $F$ with multiplicity. The count is invariant under an invertible affine substitution and the displayed factor contributes $-2e$. A strict decrease forever is impossible. We obtain [finitely many rational functions](SigmaRailPaper.lean#L553) $a_i=f_i(q_i)$ satisfying the links identically.
3. [Stabilize the denominators](SigmaDockPaper.lean#L184). If $V,V'$ are the monic reduced denominators and $Y=mT+b$, then $V\mid V'(Y)(T^2+T+1)$ and $V'(Y)\mid VY^2$. The number of roots in $F$ stabilizes first, then the degree $d$, giving $V'(Y)=m^dV$. For $d>0$ the displacement $t_i=q_i-c_i$ from the mean root scales by $m$. The ratio $V_i(q_i)/t_i^d$ is constant. One chart occurs at infinitely many different bases, forcing that ratio to be one and [each denominator to be a pure power](SigmaDockPaper.lean#L406). A numerator of higher degree would give another invariant, its leading coefficient times a positive power of the displacement, contradicting these same distinct visits.
4. [Exclude a genuine pole](SigmaBuoyPaper.lean#L630). At any shift-invariant moving prime the prime coordinates are units. Away from finitely many sizes of $t_i$, both $c_i$ and the value $\alpha_i$ of the fraction at infinity are units by the ultrametric inequality. Write $R_i$ for the numerator at $c_i$. The two [coefficient identities](SigmaDockPaper.lean#L669)
$$
\alpha_{i+1}m_i^2=\alpha_i+1,\qquad
R_{i+1}c_{i+1}^2=m_i^d R_i(c_i^2+c_i+1)
$$
show that on regular steps the residue size cannot increase and must fall if the displacement size changes. This gives [finitely many sizes](SigmaBuoyPaper.lean#L340) at each prime. The additive orders of the slope list are vectors in a fixed finite-dimensional space, so finitely many vectors suffice to compare all prefix sums. Equal orders at every invariant prime determine a displacement up to sign, forcing [finitely many actual displacements](SigmaBuoyPaper.lean#L590), a contradiction.
5. [Exclude polynomial cofactors of degree at least two](SigmaShorePaper.lean#L434). Put $D=\deg(T^2f_i(T))$. Leading coefficients force products of slopes into a finite set. The second coefficient gives translated coordinates with update $z_{i+1}=m_i(z_i+1/D)$. In a minimal set of colors supporting arbitrarily long intervals, each color returns with bounded gaps. Color by the polynomial and the running slope product. Returns to a color with least absolute product move the base by at most the number of elapsed steps. This contradicts [the gaps after multiples of a factorial](SigmaShorePaper.lean#L47). Degree at most one would give finitely many simultaneous affine predictions of both primes, [already excluded](SigmaShorePaper.lean#L546).

## Verification

Use [the pinned checkouts](README.md#reproduction) and keep the [sibling directory](../Erdos409Tone) alongside this one. Run

~~~sh
python3 -u check_shore.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~

The [checker](check_shore.py) selects 380 application modules and 916 external modules. The [manifest](shore.json) supplies the source hashes and expected axiom reports for the five new modules and seven earlier papers.
