# A uniform bound for switching affine rules in prime chains

Take primes $a_i,q_i$ in $(M,M^d]$ with $q_i=2$ modulo $3$ and

$$a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1),\qquad 0\le i<L.$$

The following two theorems use only these hypotheses on the chain, except for the extra assumption in the first result. We do not require distinct primes.

* [**SigmaChord.switching**](SigmaChordPaper.lean#L2626). Fix a memory length $r$ and a finite set $Z$ of rational affine functions of $2r$ variables. Suppose each of $a_{i+r}$ and $q_{i+r}$ is the value of some function in $Z$ on the preceding $r$ pairs. Choose the functions independently at each step, with arbitrary switching. Then $L$ is bounded by a constant depending only on $d,r,Z$.
* [**SigmaChord.escape**](SigmaChordPaper.lean#L2736). Fix $r$ and prescribe for each $j$ a finite list $C_j$ of nonzero homogeneous rational linear forms in $r$ variables. There is a bound $B$ depending only on $d,r,(C_j)$ such that if $L\ge B$, some subinterval $[i,i+j]\subseteq [0,B]$ supplies an ordered $r$-tuple chosen from $1,a_i,q_i,\ldots,a_{i+j},q_{i+j}$ at which every form in $C_j$ is nonzero. In particular $C_j$ can include **all** nonzero integer forms whose coefficients have absolute values at most an arbitrary prescribed $H(j)$. The list depends on the width of the chosen interval. The [definition](SigmaChordPaper.lean#L2682) ignores any zero forms in the input.

The bounds are ineffective. This is supplementary research for [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). An arbitrary chain has no prescribed prediction rules. The general fixed-length hitting-set question and the termination problem remain open in this work.

## Argument

1. Take arbitrarily long chains, encoding a chain and a starting position by a natural number. There is a proper shift-invariant filter on these samples along which the remaining length tends to infinity. Choose a minimal such refinement and then an ultrafilter $u$ refining it. The supremum of all positive shifts of $u$ is the minimal filter, so every set in $u$ [returns at some positive offset](SigmaChordPaper.lean#L2329). The scale tends to infinity since the states strictly increase.
2. Consider all coordinate sequences at fixed offsets as rational-valued germs along $u$. Suppose they and $1$ span a finite-dimensional rational space, with basis $f$ chosen among them. The transitions imply that **one positive integer clears every coefficient of every row at every time** in this basis.
   * At each fixed prime $p$ every coordinate is a unit. Rational independence of the columns persists over the $p$-adic field. Choose a basis with pairwise incomparable sizes up to constant $p$-adic factors, for both the coordinate space and its cubic products. A finite specialization of these sizes gives ordinary weighted norms, multiplicative on triple products. In a tie, compare the original germ sizes to keep a unique leading product. The transition propagates norm bounds and hence [bounds each coefficient](SigmaChordPaper.lean#L1108).
   * If arbitrarily large primes admitted a first bad row, take an ultrafilter on such primes. For this row and its partner, ordinary rational evaluation vectors that make the values too small lie in proper rational subspaces. Choose an actual evaluation of the basis avoiding both, also preserving all cubic identities. Its entries are integral at almost every prime in the new ultrafilter. The previous step has integral rows, so the product at the next step is integral, a contradiction. This [leaves finitely many primes](SigmaChordPaper.lean#L1559) and yields the [common denominator](SigmaChordPaper.lean#L1699) $D$.
3. Choose a positive return $h$ agreeing on all basis residues modulo $3D$, all transition identities, and a finite initial segment containing the basis. Every fixed row evaluated on the shifted basis is integral and has the required residue. Propagate equality to the actual coordinates by induction. At the next state $a q^2$, the predicted signed integers $b,r$ satisfy $b r^2=a q^2$ with $|b|<a q^2$, because all earlier basis observations are smaller than this state by an unbounded factor. Thus $|r|=q$ and the [residue fixes its sign](SigmaChordPaper.lean#L1815).
4. Every row now evaluates at offset $h$ on the shifted basis. One linear map realizes this shift on all coordinates. Both shift spans are finite dimensional, contradicting [the recurrence obstruction](README.md). This proves [infinite rational dimension](SigmaChordPaper.lean#L2254). Any window condition forcing finite dimension therefore [bounds the length](SigmaChordPaper.lean#L2490). Under switching rules, the ultrafilter picks a specific rule at each offset. Failure of the escape statement would force dependence of any $r$ observations by selecting a form from one fixed finite list.

## Checking the proof

Compile and check [SigmaTonePaper.lean](README.md#verification) first. In the same environment run

```sh
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SigmaChordPaper.olean SigmaChordPaper.lean
leanchecker --verbose SigmaChordPaper
```

Both Lean 4.33.1 and 4.34.1 passed these checks on the same source, SHA-256 `5e53bee96aa164ff7676ff36b8a63c70587b56cc6e7aa3b06ee5cf25e69a0417`. The four printed axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`.
