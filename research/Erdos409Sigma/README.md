# Moving prime powers in the σ(n) − 1 iteration

These supplementary Lean proofs address [Erdős 409, the σ(n) − 1 variant](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). The termination problem and its steps R1.H2, R2.H1 and R2.H2 remain open here. Each folder includes its verification instructions.

[Exclusion at height one](BAY.md) shows that at a sampled fifth-power start no positive integer of height exponent at most one generates the starting value algebraically over the table field. It includes a finite obstruction to affine returns of integral quintic trajectories.

[Integral polynomial trajectories](FOAM.md) carry the preceding single-parameter hypothesis through a growing interval. One listed integer polynomial and one sign parameter suffice for all steps of a subpower-length run satisfying the stated roughness and transition conditions.

[Polynomial recovery](GALE.md) shows that if a single integer of height at most one in units of log M algebraically determines a boundary input over the table field, every divisor at every fixed later position is a polynomial in that integer of degree at most eight. The existence of such a parameter remains open.

A [finite basis drawn from actual divisors](WAVE.md) spans every fixed offset after a varying interior shift, over a field determined by one short label and the sample level. This strengthens algebraic recovery at the fifth-power boundary. Termination remains open.

## Divisors at the fifth-power boundary

[The orbit theorem](SAIL.md) recovers all divisors at fixed offsets from any interior shift in a family of long runs. It includes [a polynomial transition criterion](SigmaWakeClosed.lean) that handles fourth powers. Run `--target SigmaSailOrbit`.

## Mixed prime transitions

[Simultaneous recovery](HARBOR.md) covers mixed chains without an independence hypothesis. It supplies one closed field over a fixed seed, a short common label and finitely many actual factors for all fixed positions. Run `--target SigmaHarborResult`.

## Countability of fresh splits

[The countability theorem](FERRY.md) allows arbitrary relative sizes of the distinct input primes under a polynomial upper bound. The balanced case also admits [one common label](SigmaFerryLabel.lean) for an arbitrary well ordering. Run `--target SigmaFerryLabel`.

## Algebraic recovery from a single short label

[One common label](SEQUENCE.md) of arbitrarily small exponent suffices for an infinite sequence of balanced splits under a triangular algebraicity condition. See [the theorem](SigmaSequenceResult.lean) and run `--target SigmaSequenceResult`.

## Replacing prime coordinates with generators of small total height

[The aggregate height bound](ECHO.md) applies to finite triangular families of nearly balanced splits with varying logarithmic slopes. Each new generator differs from a short power monomial in the two primes by an element algebraic over the earlier coordinates. See [the main theorem](SigmaQuotaTotal.lean) and run `--target SigmaQuotaTotal`.

## Logarithmic slopes for three prime factors

[The power ratio criterion](PITCH.md) gives a common field in which any remaining split of a known input into three primes of comparable logarithmic size must have genuinely varying logarithmic slope. See [the dichotomy](SigmaPitchDichotomy.lean), which can be checked with `--target SigmaPitchDichotomy`.

## Three prime factors at a known state

[The mixed determinant argument](ACCORD.md) shows that adjoining any one of three primes determines the other two algebraically. The new [result](SigmaAccordTriple.lean) holds simultaneously with the one-root bound. Use the extra argument `--target SigmaAccordTriple` to check it.

## Polynomial height bounds for the prime transitions

[The variable power argument](TALL.md) gives a set of at most $D+1$ generators when the input values and the starting value are at most $M^D$, with the next prime above $M$. The exponent can be any fixed positive integer. Run the checker with the extra argument `--target SigmaTallPropagation`.

## Frequent triples of distinct primes

[The fourth-power sieve and the two-step estimate](TRIO.md) ensure that in a positive proportion of the blocks below we can take three different primes in every slightly enlarged window, for all sufficiently large fixed $k$. See the [uniform statement](SigmaTrioOrbit.lean) and the [finite counting result](SigmaQuarticMarkSparse.lean).

## Balanced products at the fifth power

[The necessary condition at quintic height](HEAVY.md) gives disjoint blocks containing many terms $a(qr)^2$ with all primes near the index on the logarithmic scale. The two repeated primes may coincide. The [formal statement](SigmaHeavyOrbit.lean) is uniform in the starting value.

## A subpower length bound at any fixed exponent

[The prime-pair chain bound](ROUTE.md) excludes sufficiently long chains of length $n$ below $n^D$ for each positive integer $D$, with the repeated prime congruent to two modulo three. The argument uses [control by a field with at most $D+1$ generators](TALL.md) at the corresponding prime scale.

## Growth at every exponent below five

[The near-quintic estimate](QUINTIC.md) gives a lower bound of $Cj^r$ for the $j$th iterate in a counterexample to R2.H2, eventually and uniformly in the starting value, for any fixed real $r<5$ and $C>0$. The [formal statement](SigmaQuintEventual.lean) also gives a sufficient subsequence condition for a squarefree iterate. The endpoint $r=5$ and faster orbits remain open.

## Six generators for the prime transitions

[The triangular argument](TRIANGULAR.md) puts the two coordinates and the successor state of each qualifying cell in the relative algebraic closure of a field with at most six generators. The hypotheses include a broad initial state and a fifth-power height bound. Use the [verification record](checks/triangular.log) or run the checker below with the extra argument --target SigmaTriPropagation.

## A fixed growth exponent strictly above four

[STRIDE.md](STRIDE.md) proves [uniform eventual growth](SigmaFreshEventual.lean) of a possible counterexample to R2.H2. There is a fixed positive integer $D$ such that $x_j/j^{4+1/D}$ tends to infinity. The proof combines [sampling the orbit](SigmaFreshAlbum.lean), [short-time prediction](SigmaRangeProgram.lean), [matrix evolution at a returning position](SigmaRepeatProgram.lean) and [interlacing the phases](SigmaStrideCycle.lean). No numerical value of $D$ or general upper bound is obtained.

## Predicting initial segments from a single table value

[FORECAST.md](FORECAST.md) gives a common rational program for initial segments of the interior of a uniformly broad quartic chain, under a length hypothesis. It uses [independent pairs](SigmaRemovePlane.lean), [finite linear rank](SigmaBankFinite.lean) and [uniform uniqueness](SigmaReachRigid.lean). The theorem is [SigmaReach.Stage.program](SigmaReachProgram.lean).

## Dependence at the quartic boundary

[REWIND.md](REWIND.md) proves that uniformly broad quartic prime chains of subpower length growing faster than a logarithm have algebraically dependent triples in their interior. The [first failure of a recurrence](SigmaRewindImpossible.lean) would recover three independent coordinates from just two, even for a singular companion matrix. The proof also shows that [independence of the first two coordinates propagates backward](SigmaMarks2Backward.lean).

## A common recurrence in the three-variable case

[MATCH.md](MATCH.md) proves a simultaneous linear recurrence on a two-sided sequence of broad quartic chains whose consecutive triples are independent. [The linear rank argument](SigmaShortRankStable.lean) minimizes the number of algebraic generators required under small lists of labels and uses diagonal selection to remove these labels. It also [weakens the independence hypothesis](SigmaBorderIndependent.lean) for the two-variable uniqueness theorem in [BORDER.md](BORDER.md).

## The three independent coordinates at exponent four

[THIRD.md](THIRD.md) treats broad chains under a quartic bound up to a subpower. When the initial cofactor and the first two bases are algebraically independent over the table constants, [the next triple is independent](SigmaTripleStepForward.lean). A [four-step formula](SigmaTripleStepMotion.lean) controls the motion of the third base by the fourth. [A separate test](SigmaTripleStepFresh.lean) rules out a table-valued second base from an independent initial pair. The results use a trilinear Jacobian and do not require an a priori list of algebraic equations for the chain.

## Two-dimensional uniqueness at exponent four

[BORDER](BORDER.md) rules out alternate square transitions at a nontrivial subpower change of scale for a broad, generic prime pair followed by two algebraic square bases. The bound on the intermediate state is $N^{4+o(1)}$. The proof controls the saturated Jacobian denominator, proves transversality at the middle prime, and applies a finite-dimensional differential obstruction at the initial prime.

## Frequent large cofactor products

[CROSS](CROSS.md) proves that any sufficiently long part of a putative R2.H2 counterexample below $N^5$ contains more than $N$ distinct indices with adjacent states $a q^2,b r^2$ with all four primes above $N$ and $ab>N^{4-\varepsilon}$. A length of $C_\varepsilon N(1+\lfloor\log_2(N^5)\rfloor)^2$ suffices. The finite-chain theorem permits individual cofactors above $N^2$ whenever the geometric mean of adjacent cofactors stays sufficiently small.

## Growth at all exponents below 4

[FOUR](FOUR.md) proves $Cj^{3e+d}<x_j^e$ for all sufficiently large $j$ in any counterexample to R2.H2, uniformly in the starting value, whenever $d<e$. The finite theorem permits the two primes to range separately up to $N^{1+d/e}$ within the quintic bound on the state.

## Growth at all exponents below 11/3

[CLEAN](CLEAN.md) proves $Cj^{3e+d}<x_j^e$ for all sufficiently large $j$ in any counterexample to R2.H2, uniformly in the starting value, whenever $3d<2e$. A finite counting argument gives a repeated block with control of denominators and absolute values under linear maps. This control, together with the Jacobian estimate, forces exact continuation of the match.

## Growth at all exponents below 7/2

[HALF](HALF.md) proves $Cj^{3e+d}<x_j^e$ for all sufficiently large $j$ in any counterexample to R2.H2, uniformly in the starting value, whenever $2d<e$. A joint denominator estimate and a comparison in both directions extend the prime chain bound to the full product range $(a_iq_i)^e\le N^{2e+d}$ with $2d<e$.

## Growth at all exponents below 13/4

[WIDE](WIDE.md) proves $Cj^{3e+d}<x_j^e$ for all sufficiently large $j$ in any counterexample to R2.H2, uniformly in the starting value, whenever $4d<e$. The finite chain argument allows $(a_iq_i)^e\le N^{2e+d}$ by controlling the common field of varying transition scales.

## Lower growth with exponent 28/9

[GROWTH](GROWTH.md) proves $j^{28}<(K(1+\lfloor\log_2(j^5)\rfloor))^{28}x_j^9$ for each putative counterexample to R2.H2 and $j\ge1$. The constant $K$ is absolute. A related finite theorem gives a single set of at most $N^{1-\delta}$ states hitting every sufficiently long chain of primes in $(N,N^{10/9}]$, with length threshold $O(\log N)$.

## Linear recurrences and continuation

[DYNAMICS](DYNAMICS.md) proves that certain two-sided words over a characteristic-zero field obey a common linear recurrence, and that a recurrence holding at every negative shift continues through zero. It also includes the logarithmic length bound for finite rational recurrences in prime chains.

## Constant size covers

[CONSTANT](CONSTANT.md) reduces the list lengths in the five results on state equations, surfaces, rational rules, linear spaces and two-way prediction to constants independent of the level. The state equations for four transitions apply throughout the quintic range. The proof converts a positive proportion in every large subset into a bounded list of equations.

## Backward prediction with at most two failures

Under the size bounds in [DIMENSION](DIMENSION.md), [REVERSE](REVERSE.md) gives $O_m(\log N)$ lists of rational functions outside a power-saving set of starting states. Each covered chain follows one list at every position. It predicts the next base from the current triple in every window and the previous base from the following triple with at most two exceptions. The degree bound depends only on the length.

## A quadratic obstruction from both primes

Under the wider height assumptions in [PLACE](PLACE.md), [BOTH](BOTH.md) gives a power saving for short lists of quadratics in $q_1$ with bounded-degree polynomial coefficients in $a_0,q_0$. It also treats congruences at the next cofactor $a_1$.

## A dimension bound independent of length

For any fixed $m$ and $m+3$ transitions with both primes at positions $0$ through $m+2$ at most $N^{10/9}$, [DIMENSION](DIMENSION.md) covers $(1,a_0,q_0,\ldots,a_m,q_m)$ by $O_m(\log N)$ rational linear subspaces of dimension at most 19 outside a power-saving set of starting states. The proof uses an integer projection lemma over a relatively algebraically closed field.

## A numerical range for the degree of the surface

For three transitions with both primes at each of the first three positions at most $N^{10/9}$, [DEGREE](DEGREE.md) covers $(a_0,q_0,q_1)$ by $O(\log N)$ rational polynomial equations outside a power-saving set of starting states. Each covered point has a listed equation irreducible over $\mathbb Q$ of total degree at least 4 and at most 17, nonsingular there.

## Logarithmically many rational rules

For four prime transitions with both primes at each of the first four positions at most $N^{10/9}$, [MENUS](MENUS.md) gives $O(\log N)$ bounded-degree rational rules predicting $q_2$ from $a_0,q_0,q_1$, outside a power-saving set of starting states. On a fixed bounded-degree surface the number of rules is bounded independently of the level and coefficients.

## Planes in three consecutive bases

Under the size bounds of [RECOVER](RECOVER.md), [PLANES](PLANES.md) gives a power saving in the number of starting pairs on a short list of planes in $(q_0,q_1^n,q_2)$ for any fixed positive integer $n$. This includes lists of lines in the two signed base differences.

## Avoiding equations and congruences two positions apart

[Three transitions](RECOVER.md) in the $N^{10/9}$ range of the rational rule theorem have a power-saving number of starting pairs on any sufficiently short list of bounded-degree curves in $(q_0,q_2)$. The same holds for $q_2\mid P(q_0)$ with polynomially bounded coefficients. The proof recovers a residue from two differential invariants and rules out a logarithmic primitive.

## A power saving for every list of cubics

[Three prime transitions](BRANCH.md) with $a_0,q_0,a_1,q_1\le N^{5/3}$ and $a_1a_2\le N^{10/3}$ have a power-saving number of starting pairs on any sufficiently short list of rational cubics in $a_0,q_0,q_1$. The proof uses a discriminant at $q_2$ and two reductions at $q_1$.

## Excluding rational rules for the second square base

[Two prime transitions](PLACE.md) with $a_0,q_0\le N^{5/3}$ and $a_0a_1\le N^{10/3}$ have a power-saving number of starting pairs on any sufficiently short list of bounded-degree equations linear in $q_1$. A related estimate applies to polynomial congruences modulo $q_1$.

## A list of rational rules for the next square base

[Three prime transitions](SHARP.md) with both primes at each of the first three positions at most $N^{10/9}$ admit at most $N^{1/k}$ bounded-degree rational rules giving $q_2$ from $a_0,q_0,q_1$, outside a power-saving set of initial pairs. Here $k$ can be any fixed positive integer.

## A power saving at the small-cofactor edge

[Five transitions](DOUBLE.md) with $a_0,a_1,a_2,a_3\le N^{1+1/d}$ give at most $N^{d/(d+1)}$ possible starting pairs for some fixed $d>0$ and all large $N$. This includes states at quintic height and allows chains to merge. The proof establishes a differential height bound by using two disjoint ranges of primes in the affine congruence argument.

## Two small cofactors force a differential test

[Two prime transitions](TABLES.md) with both initial cofactors of size $N^{1+o(1)}$ and sufficiently distributed starts force the next base to be algebraic over the input and a field of constants. A weighted Jacobian must violate a specified height or denominator bound. The argument proves linear disjointness for the fields of bounded logarithmic height and subpower tables.

## A square transition with two height bounds

[The two-space obstruction](ORBIT.md) forces the inverse of $a+1$ or of the next square base into the algebra generated by the larger space. The arithmetic consequence is a conditional independence test allowing different heights for the two prime coordinates. A standalone Mathlib checker covers the algebraic theorem.

## Six consecutive base differences

[Fixing the offsets](PINNED.md) throughout six transitions allows at most $N^{95/96}$ starting pairs for all sufficiently large $N$, uniformly in the offsets. Three transitions already give a bounded-degree plane curve if their four bases lie on an affine line with bounded integral anchors.

## A large gap among four transitions

[Four transitions](OFFSET.md) force a base gap with $|q_{i+1}-q_i|^{2048}>N$ once $N\ge8^{2048}$. [Small affine relations](AFFINE.md) give additional length bounds with a cofactor margin. The proof uses only Mathlib and provides a standalone checker.

## Two consecutive slopes and a bound on quartic trajectories

[Two prescribed slopes](TWIN.md) allow at most two distinct initial quadratic graphs for a path of three affine changes with 2-adic unit slopes. In a quartic trajectory with the given odd samples, the length is at most $2s^2+4$ if at most $s$ slopes occur. All sixteen new modules in this argument use Mathlib.

## Equations in arbitrary observations

[The ordered basis argument](ORDERED.md) gives a single equation in $D+1$ arbitrary observations on short intervals at scale $q_0N^{D-1/h}$, and a list of at most $N^{1/h}$ equations in five arbitrary observations for all runs. It gives a fixed equation in three observations when all square primes exceed $N^{5/3}$ by a fixed power.

## A logarithmic list at quintic height

[The uniform cover](SAVING.md) gives one list of $O(\log N)$ nonzero bounded-degree equations for the four-transition records $(X_0,q_0,q_1,q_2,q_3)$ of all prime chains at level $N$, allowing fewer than $N^{1-\delta}$ exceptional starting states for an absolute $\delta>0$. A version for other lengths uses a strict power margin. The argument combines the affine selection theorem with the relative Jacobian bound.

## Affine congruences preserving polynomial sparsity

[The selection theorem](HASH.md) extracts many points on a single affine congruence modulo a squarefree integer between $N^{a/(a+1)}$ and $N$, with one coefficient fixed to one. It applies to sufficiently large families of polynomially bounded integer vectors in dimension at least two under a nonconcentration hypothesis for bounded degree hypersurfaces. The selected family retains a prescribed degree of nonconcentration.

## A list of all starts in six transitions

[The starting pair theorem](STARTS.md) bounds **all** possible initial pairs in six transitions at heights up to $N^{3+1/e}$ for some fixed positive integer $e$. For another absolute positive integer $k$ their number is at most $N^{k/(k+1)}$. The same bound holds for the first signed differences. The proof also checks the low range hypothesis of the reduction to terminal counts in boxes.

## Sparse repetitions under rational affine changes

[Affine changes](SHIFTS.md) in the four prime coordinates of a transition produce at most two different output square bases, apart from $O(N^{200640/200641})$ positions in any run below $N^5$. The coefficient bound is a small absolute power of $N$. For $q_i\equiv 2\bmod 3$, this also bounds the number of triples of consecutive transitions obtained from a prescribed collection of templates.

## A uniform power gain

[The power bound](POWER.md) gives absolute $d>0,J$ such that every hypothetical counterexample to R2.H2 satisfies $x_j^d>j^{3d+1}$ for every $j\ge J$. The key new estimate counts families of six-transition prime chains with both input coordinates at most $N^{1+o(1)}$, using polynomial interpolation along local curves.

## Local curve constraints

[The strip theorem](STRIP.md) covers all six-step prime chains with their first six heights at most $N^{3+1/d}$ for an absolute $d>0$. One of the first four positions belongs to a set of at most $N^{0.99}$ exceptions or lies, up to order, in a set covered on each narrow strip by boundedly many curves of bounded degree. The power bound above controls dense families by adding the next pair to the analysis of the curves.

## A cubic times logarithm lower bound

[The stronger estimate](LOGGROWTH.md) gives absolute constants $K,J$ such that every hypothetical counterexample to R2.H2 satisfies $j^3\lfloor\log_2 j\rfloor<Kx_j$ for every $j\ge J$. It follows from a uniform count for families of short prime chains in boxes with a slowly increasing multiplier.

## Uniform growth for each hypothetical counterexample to R2.H2

[The supercubic bound](SUPERCUBIC.md) gives a common threshold $J(C)$ for all initial values satisfying the unitary divisor condition. If no term is squarefree, then $x_j>Cj^3$ for every $j\ge J(C)$. The proof counts families of short prime chains, using [four incompatible pairs of derivations](NOFRAMES.md) in a rational ultraproduct.

## Congruences at the third prime

For every fixed nonzero integer polynomial $P(Q,R)$, the [congruence theorem](RESIDUECOUNT.md) bounds positions satisfying $q_{i+2}\mid P(q_i,q_{i+1})$ by $o(N)$ uniformly in the chain. The first two pairs and $q_{i+2}$ lie in $(N,CN]$ and three transitions must be available. The same note gives two normalized derivations preserving the height bounds on the triple field.

## A four-variable relation uniform across all chains

For each fixed $C$, the [four-coordinate theorem](FOURRELATION.md) supplies a single nonzero rational polynomial vanishing on $(q_i,a_i,q_{i+1},q_{i+2})$ at every eligible position for all sufficiently large levels. The four arguments are at most $CN$ and a third transition must be available. This uses a normalized three-variable Jacobian and an additional local estimate on the fourth axis.

## Sparse intersections with fixed surfaces

For any fixed nonzero rational polynomial $P$, the [three-coordinate theorem](TRIPLEDENSITY.md) bounds the number of positions with $P(q_i,a_i,q_{i+1})=0$ by $o(N)$ uniformly in the chain. Here both pairs lie in $(N,CN]^2$ for fixed $C$ and a further transition is available. The key identity cancels a factor of $q_{i+1}$ in the normalized Jacobian.

## Differentiating along a shared coordinate

[The normalized derivative theorem](SATURATION.md) controls both the height and the denominator of a derivative multiplied by the next square base. It uses arbitrarily many algebraically independent samples over one common coordinate. A separate selection theorem supplies such samples from a positive proportion of marked positions in prime chains.

## From prime pairs to a differential obstruction

For [diffuse samples](BRACKETBOUND.md) of two-step prime chains on a linear scale, the first two coordinates are algebraically independent over the field of negligible height. If the next square prime is algebraic over them, two algebraic functions of controlled height and denominator must violate the corresponding bound for their normalized Jacobian. The proof combines a moving-curve estimate, a subspace cover, and a descent of the spectral obstruction to arbitrary fields of characteristic zero.

## Differential obstructions for a square transition

[Two algebraic results](SPECTRUM.md) address the transition $br^2+1=(a+1)(q^2+q+1)$. If the four entries belong to a finite-dimensional space closed under a Poisson bracket with $\{q,a\}=r$, the algebra they generate together with that space must contain $1/r$ or $1/b$. The base field is algebraically closed of characteristic zero and both outputs are nonzero. The second result gives a divisibility and a dichotomy for integral tangent vectors to two transitions. [All three modules](check-spectrum.py) use only Mathlib.

## Two nearby visits with arbitrary prime residues

[Nearby visits](REPEATVISITS.md) count a mark followed by another one or two transitions later. Members of the moving family can be different at the two times. The proof bounds the number of starts with prescribed consecutive bases by $N^{1/H}$ for every fixed $H>0$ in just three transitions. For prescribed bases at distance two it removes the earlier coprimality hypothesis. All these statements allow arbitrary residues.

## Two bases separated by an unknown row

[Two prescribed bases](SEPARATED.md) at distance two leave at most $N^{95/96}$ possible starts over all runs with at least four transitions, assuming the later base is coprime to $q^2+q+1$ for the first base $q$. The proof applies two independent divisibility conditions to the unknown middle pair. It also gives a uniform list of signed differences for a growing list of prescribed base pairs.

## Returns to a prescribed prime

[Returns](RETURNS.md) gives a power saving for all visits to a fixed cofactor and for visits to a fixed squared base with cofactor in any prescribed interval of width $N^2$. The same proof extends single-visit counting to moving curves containing full coordinate lines, with an interval condition only on the remaining vertical fibres.

## Counting visits in a prime run

[Visit counts](FIBRES.md) bound the number of times a state value lies on a member of a growing family of quartics and quintics, for runs of arbitrary length. The result also bounds triples on moving plane curves and single visits away from full coordinate lines. The proof changes variables by a rational displacement and uses prime values to recover integral coefficients throughout a repeated segment.

## A uniform saving after one quartic mark

[Quartic states](QUARTICLIST.md) give a list of size at most $N^{399/400}$ after one marked value even when the remaining length is just $\lceil N^{1/k}\rceil+3$ for any fixed $k>0$. The threshold for $N$ may depend on $k$. A second statement combines quartics and quintics, including both orientations of quadratic graphs and the cubic cofactor graph.

## A divisor bound for quartic paths

The [length bound](QUARTICSTEP.md) for a quartic path depends only on the number of divisors of the square of its leading coefficient. Under the two-transition lifting hypothesis, the same strict order controls actual prime runs from a small exceptional set. [Replay the eighteen modules](check-quarticstep.py) with Mathlib on Lean 4.33.1 or 4.34.1.

## A common list from one quintic state value

[One marked state](STATELIST.md) now suffices to control the next segment of an arbitrary prime run. For a growing family of rational quintics, a common list of sublinear size meets every sufficiently long segment starting at a marked state. Only the state value needs to lie on one of the quintics. The argument lifts a short prefix and extends it one row at a time outside a common exceptional set.

## A power saving for long quintic polynomial paths

The [counting theorem](LONGPATHS.md) bounds all simultaneous prime inputs on any quintic polynomial path of length at least a fixed positive power of the scale. A translated return forces a nonconstant arithmetic progression in one prime coordinate. The bound also gives a common list of first signed differences for a growing family of paths. [Replay the ten modules](check-longpaths.py) with Mathlib on Lean 4.33.1 or 4.34.1.

## One integral substitution and a translated return

[Integral paths and local recovery](LOCALSHAPE.md) give a uniform bound on the leading coefficient along a polynomial family with many prime samples. In degree five, the resulting small affine relations hold across changes in which factor is linear. If quadratic bases never occur consecutively, a long integral path repeats an entire row up to translation by a bounded integer. The [seven-module replay](check-localshape.py) uses Mathlib on Lean 4.33.1 and 4.34.1.

## Size and congruence tests after three marked rows

Suppose the first three rows of a prime chain lie on any members of a small family of plane curves. Under the usual residue conditions, the [signed-difference theorem](SigmaShapeBoundsAll.lean#L466) supplies one sublinear list for all such segments. Segments which miss it in the first three steps must satisfy a single set of restrictions throughout a common inner interval. Either every state is nearly fourth-power size or larger and the bases agree modulo four, or every state is nearly fifth-power size and each adjacent pair includes a cofactor of nearly cubic size. The [exact exponents and remaining hypothesis](SHAPEBOUNDS.md) make the test independent of the parametrization.

## Quadratic slopes and integer samples

In a [degree-four path](RIGIDPATHS.md) with odd bases and cofactors $1\bmod4$, every interior slope is a 2-adic unit and [all interior input bases agree modulo four](SigmaDyadicAll.lean#L494). Independently, a [uniform counting theorem](SigmaLatticeAll.lean#L653) bounds the number of inputs $t\in[0,N^k]\cap\mathbb Z$ where a rational polynomial of degree $d>0$ takes integer values within $H\ge1$ of a prescribed integer. The count is at most $(NH^h)^{1/(dh)}$ for each fixed positive $h$ and all sufficiently large $N$, uniformly in the polynomial, center and radius. See [the two proofs and reproduction instructions](LATTICE.md).

## Three rows on a moving family of equations

For $K\ge3$ and $h\ge5$ take up to $N^{1/(12h)}$ plane equations of bounded bidegree. The first three rows may select their equations independently and the later rows are unrestricted. If the second and third bases are $2\bmod3$, one of the first three rows lies on a common list of $N^{47/48}$ pairs or starts one of at most $N^{1/(3h)}$ [rigid paths](SigmaRigidPathsAll.lean#L1044). In degree four no normalized quadratic chart recurs. In degree five each adjacent pair includes a cubic cofactor chart. [Proof and single-mark variant](RIGIDPATHS.md). Long paths of these types remain to be analyzed.
## From a single graph visit to an entire polynomial path

A single polynomial constraint on the first state gives a short list of [polynomial paths of any fixed length](SigmaContinuationAll.lean#L982) outside a set with subpower count in every interval of length $N$. For a polynomial graph in the smaller prime, [one list of exact exceptional pairs](SigmaContinuationAll.lean#L1152) has size at most $N^{(2h+1)/(3h)}$ for each fixed positive $h$. All later rows are unrestricted apart from the transition and the prime box. [Proof](CONTINUATION.md) uses the univariate sieve and interpolation. The possible polynomial paths still require analysis.

## Plane equations depending on the scale

For every fixed bound on the two degrees, the [moving plane curve theorem](SigmaAtlasAll.lean#L1194) gives a single length and a list of at most $N^{24/25}$ exact prime pairs for each equation at scale $N$. The equation can change with $N$ with no height bound. Every segment of that length on the equation hits the list before its last row. The [joint form](SigmaAtlasAll.lean#L1311) handles up to $N^{1/50}$ equations with one list of at most $N^{49/50}$ signed differences. [Proof and reproduction](ATLAS.md) include a sieve for fixed next prime factors and the [precise remaining concentration hypothesis](SigmaAtlasAll.lean#L1366).

## Moving quadratic and cubic graphs

Take any fixed number of graphs from the nonlinear cases of [the moving curves result](SLAB.md). The coefficients can change with $N$. A [single list of at most $N^{24/25}$ exact prime pairs](SigmaTurningAll.lean#L1818) meets every sufficiently long segment on these graphs. Its length threshold is uniform in all coefficients. The [proof](TURNING.md) uses a strict increase of vertex values in degree four, a bounded displacement on returns in degree five, and gaps between primes. It needs only Mathlib and the two earlier integral point modules.

## Two steps from a moving plane curve

For at most $N^{1/50}$ equations of bounded degree in the first pair, a [single list of size at most $N^{49/50}$](SigmaSlabAll.lean#L487) covers every visit with both primes at most $N^{5/3}$ and two more transitions. In the full quintic range, [outside a common list of size at most $N^{99/100}$](SigmaSlabAll.lean#L984) the smaller prime is in a short list or the larger is a quadratic or cubic polynomial in the smaller. See [the exact degree alternatives and proof](SLAB.md).

## Uniform bounds for moving plane curves

Fix the degree bound and allow the curve to change with the samples. For integer pairs $x\le B^{42},y\le B^{75}$ in the nonnegative quadrant, [all but $B^{23}$ points](SigmaMovingAll.lean#L949) lie on a bounded number of vertical lines or graphs of rational polynomials of degree at most three. The degree drops to two for $y\le B^{50}$ and to one for $y\le B^{42}$. There is no coefficient bound. See [the proof and the three boxes](MOVING.md).

## Small families of hypersurfaces for all quintic records

Every four-transition record $(X_0,q_0,q_1,q_2,q_3)$ lies on one of [at most $N^{1/h}$ hypersurfaces](SigmaNearAll.lean#L1518) of degree bounded in terms of $h$, for any fixed positive integer $h$ and $N\ge2^h$. The equations can vary with $N$. A single equation works for [all shifts $0\le i\le L$](SigmaNearAll.lean#L1413) of a chain with $L+4$ transitions when $(4L)^2\le N$ and the initial $L$ cofactors are at least $N$. See [the estimate for two nearby records](NEAR.md).

## Two chains with a common first square base

If the first terms are $a x^2$ and $b x^2$, take two transitions on each arm in the quintic box. Under $(x a b)^2\le N^7$, a [fixed nonzero polynomial](SigmaForkAll.lean#L1083) vanishes on $x,a,y,b,s$, where $y,s$ are the next square bases. For each sufficiently large $x$ and each scale $N$, [one plane curve of bounded degree](SigmaForkAll.lean#L1335) contains all $(a,y)$ with $(xa^2)^2\le N^7$. Its coefficients may depend on $x$ and $N$. See [the joint logarithmic Jacobian bound](FORK.md).

## Small affine relations cannot persist

For $B\ge2$ and $N\ge B^{756}$, consider $B^{165}$ transitions in the quintic box. [One of the first $B^{46}+2$ pairs of square bases](SigmaRaysAll.lean#L1526) satisfies $|v q_i-bq_{i+1}|>B$ simultaneously for all $1\le v,b\le B$. Two small relations give a rational cubic for $a_i$. A return to that cubic would force an arithmetic progression of primes longer than its step permits. See [the integral lifting argument](RAYS.md).

## Integer polynomials of arbitrary degree

With $16h$ transitions, a collection of $J$ integer polynomials covering the input pairs by $a_i=P(q_i)$ allows [at most $J N^{1/h}$ starting pairs](SigmaPolyGraphAll.lean#L1234). Both the degrees and coefficients are unrestricted. The polynomial may change at every position. It even suffices to count [just the possible first cofactors](SigmaPolyGraphAll.lean#L1353) in a reformulation of H1. See the [uniform sieve and equivalences](POLYGRAPH.md).

## A different affine function at every row

Prescribe $a_i=m_iq_i+z_i$ with arbitrary rational coefficients throughout a segment of $64h$ transitions. For sufficiently large $N$ there are [at most $N^{1/h}$ distinct starting pairs](SigmaDriftAll.lean#L1012). A [directed version](SigmaDriftAll.lean#L682) assigns a short hitting list to each permitted edge between functions and works for every compatible walk of $32h$ transitions. See [the two-step decrease and equivalent targets](DRIFT.md).

## Moving affine lines

For pairs $(q,a)$ admitting two further transitions, the [count on every line](SigmaSkewAll.lean#L1164) $a=mq+z$ with $m\ne0$ is at most $N^{2/3+1/(3h)}$ for every fixed positive integer $h$ and all sufficiently large $N$. The threshold is uniform in both coefficients. The [common list reformulation](SigmaSkewAll.lean#L1486) also allows horizontal and vertical lines. See the [discriminant and repeated root argument](SKEW.md).

## Approximating the larger prime

If $aq^2$ is followed by $br^2$, knowing $\min(q,a)$ exactly and $\max(q,a)$ within error $r$ leaves [at most $N^{1/h}$ starting pairs](SigmaSieveAll.lean#L1552) for each fixed positive integer $h$ and sufficiently large $N$. The [proof](SIEVE.md) includes a [uniform polynomial estimate](SigmaSieveAll.lean#L1074) for large prime squares at simple roots, with parameters that can grow polynomially, and an [equivalent common list problem](SigmaSieveAll.lean#L1750).

## Prescribing two consecutive minima

For fixed $h>0$, two consecutive minima in the quintic box leave [at most $N^{1/h}$ starting pairs](SigmaProgressionAll.lean#L628) for all large $N$. The third row must exist but its primes need not be specified. The proof uses a [square divisor bound along arbitrary progressions](SigmaProgressionAll.lean#L392) and the joint radical theorem in OpenAI Math. The [two-observation form](SigmaPairTarget.lean#L120) is equivalent to the common triple list in [PR 288062](https://github.com/lefttosolve2/open-math-agents/pull/288062). See [the proof and remaining problem](PROGRESSION.md).

## Prescribing three consecutive minima

For each prescribed triple of consecutive minima, [the first pair has at most $N^{1/h}$ possibilities](three-minima/SigmaThreeMinAll.lean#L917) for every positive integer $h$ at sufficiently large scales. The [proof and verification instructions](three-minima/README.md) use just Mathlib. This gives H2 of [the reduction to three observations](https://github.com/lefttosolve2/open-math-agents/pull/288062). The common list in H1 remains open.

## Curves on consecutive minima

Write $z_i=\min(q_i,a_i)$. If a sufficiently long segment has all the pairs $(z_i,z_{i+1})$ on a fixed finite union of plane curves, a [single list of signed differences](SigmaMinLinkAll.lean#L735) of size $O(N^{11/12})$ hits every such chain. For each linked segment of 200 steps, its first pair is on [fixed curves outside a short exceptional list](SigmaMinLinkAll.lean#L604). See [the proof](MINLINK.md) for the passage between the two kinds of curves.

## Prescribing only the smaller prime

For fixed $k\ge200$, prescribe the minimum of the two primes at each of the first $k$ rows. There are [at most a constant number of complete chains](SigmaStretchMinAll.lean#L2344), uniformly over the list of minima and the scale. When the large square bases at rows with $a_i<q_i$ are mutually comparable, one obtains [nondegenerate polynomial equations](SigmaStretchMinAll.lean#L1586) in the minima and the initial state. In general one extra integer from a bounded list suffices. See [the argument](STRETCHMIN.md) for the hypotheses, the cancellation test and the role of the relative Jacobian bound.

## Fixed plane curves in the prime pairs

For any fixed finite family of plane curves, a [single list of signed differences](SigmaCurveAll.lean#L2845) of size $O(N^{11/12})$ hits every chain with a sufficiently long segment on the curves. The primes can switch curves within the segment. No congruence conditions are needed. See the [one-curve corollary](SigmaCurveAll.lean#L2855) and the [argument and checks](CURVE.md).

## Affine lines in the differences alone

For three transitions put just the six signed differences on an arbitrary rational affine line. Both initial primes are free. Uniformly over all such lines, the number of [difference records](SigmaArcAll.lean#L6089) is at most $N^{23/24}$ and the number of [full prime records](SigmaArcAll.lean#L6155) is at most $N^{47/48}$ for sufficiently large $N$. A [common hitting set](SigmaArcAll.lean#L6214) also works for a collection of lines. [Proof and checks](ARC.md) include the local determinant argument and the passage to a polynomial curve.

## Affine lines with a free initial cofactor

For three transitions observe $q_0$ and the six signed differences. The number of possible [records of all four prime pairs](SigmaGraphAll.lean#L1865) on any affine line is $O_\varepsilon(N^\varepsilon)$ uniformly in the line. A [family of lines](SigmaGraphAll.lean#L1910) covering one window per chain yields a [common list of differences](SigmaGraphAll.lean#L1943). See [the proof](GRAPH.md) for the division argument and the obstruction to a common quadratic term.

## Three prime pairs in a linear plane

Take just three successive pairs of prime bases and cofactors. In the quintic box the six coordinates $(q_0,q_1,q_2,a_0,a_1,a_2)$ have [at most three realizations on any affine line](SigmaFlatAll.lean#L1134) and [at most eight in any linear plane](SigmaFlatAll.lean#L1069). The [first difference pairs](SigmaFlatAll.lean#L1126) obey the latter bound too. The plane condition is imposed only on those six coordinates. See [the argument](FLAT.md) for the difference between this and imposing a condition on differences alone.

## Nine complete records on any rational line

There exists one positive length $k$ such that each rational line in the $2k$ signed differences contains [at most nine records](SigmaRankOneAll.lean#L3276) from the prime chains in the quintic box. The bound is simultaneous over all box parameters $N$. It covers the exceptional profiles in the cubic test below under the stated prime and size hypotheses.

This proves the [cases of H3 with $R\le 2$](SigmaRankOneAll.lean#L3347) for every positive exponent $d$, with $T=81$. The [proof guide](RANKONE.md) describes the interpolation and the two uses of ultrafilters. The general dimension bound in H3 remains open.

## A cubic test for subspaces of signed differences

For $k$ transitions, fix a rational linear subspace of the $2k$ signed differences. When the [cubic test](SigmaPencilAll.lean#L347) holds at an edge, the [number of possible difference pairs at that edge](SigmaPencilAll.lean#L357) is at most $(3k+1)(4k+1)$. The bound applies to rational solutions, with no dimension, coefficient or primality restriction. The test is a finite collection of linear span conditions on cubic forms.

For cumulative changes $t(u_i,v_i)$ along a single line, the [list of possible scalars](SigmaPencilAll.lean#L584) has size at most nine if $u,v,u^2,uv,u^2v$ are linearly independent as time sequences. [The proof](PENCIL.md) also describes the exceptional cases left open.

## At most 4096 starting values in a space of dimension at most three

For $N\ge6$, consider six pairs of primes $q_i,a_i>N$ with $q_i\equiv2\bmod 3$, $a_i\equiv1\bmod 3$, $X_i=a_i q_i^2\le N^5$ and $X_{i+1}+1=(a_i+1)(q_i^2+q_i+1)$. Record $(q_i,a_i,X_i)$ at all six positions. On any one rational subspace of dimension at most three, the [list of possible triples](SigmaShapeAll.lean#L1249) $(X_0,q_1-q_0,a_1-a_0)$ has at most $16^3$ elements. The subspace can depend on $N$.

[The proof](SHAPE.md) uses a determinant with many prime divisors, followed by interpolation on a line or hyperbola. It uses Mathlib alone. This addresses the low-dimensional part of the cover of **full observations**. The earlier cover allows much higher dimensions, and a bound on the rank of the differences alone imposes a different condition.

## A short list of linear spaces for all the differences

For every positive integer $h$, put $R=(80(h+1)+2)^7+1$. Fix any $k$. At all sufficiently large scales $N$, the [quintic prime chains](SigmaLinearAll.lean#L1104) of $k+1$ transitions have their first $k$ pairs of signed differences in a common union of at most $N^{1/h}$ rational subspaces of dimension less than $R$. The dimension bound is independent of $k$. Each selection of $R$ coordinates on one of these spaces obeys a linear relation with coefficients of magnitude below $N^{1/h}$.

The [general cover](SigmaLinearAll.lean#L993) is elementary once a nonzero polynomial vanishing on all ordered six-tuples is given. [The argument](LINEAR.md) uses a choice of derivatives, polynomial lifting modulo prime powers and a pigeonhole argument. A separate estimate is still needed for the possible pairs inside a single subspace.

## Repeated blocks on a finite orbit segment

Under the hypotheses of R2.H2, suppose an orbit avoids squarefree numbers. Consider $m$ consecutive nonsquare cube-free entries starting at $X$, with cofactors $c_i=(x_i/\operatorname{rad}(x_i))^2\le B$. Suppose their cofactor word is $w_1^{e_1}\cdots w_k^{e_k}$, with each pattern of length at most $d$. For fixed $B,k,r$ there is a constant $C$ such that

$$\left(\prod_{i=0}^{m-1} c_i\right)^r\le X^{r+2}C^{d+1}.$$

The [orbit theorem](SigmaBlocksAll.lean#L722) allows different patterns and arbitrary repetition counts. The [arithmetic estimate](SigmaSumAll.lean#L1748) bounds a denominator after adding finitely many rational terms with small prime support. See [the proof and the case of unbounded letters](BLOCKS.md). The result leaves open the possibility of long segments without these repetitions.

## Counting admissible periodic words

Fix a bound $B$ on the cofactor in the [word problem](words/README.md). Let $P_B(M)$ count admissible infinite words starting at position zero with period at most $M$, letters between $2$ and $B$, and every letter coprime to the divisor sum of every letter. Then for every positive integer $r$,

$$P_B(M)^r\le 2^M\quad\text{for all sufficiently large }M.$$

The [counting theorem](SigmaPeriodAll.lean#L694) follows from [recognition](SigmaPeriodAll.lean#L576) by the set of letters and an arbitrarily small fixed fraction of the period bound. At large minimal periods, even the [different rotations](SigmaPeriodAll.lean#L603) must have distinct such prefixes. The [proof](PERIOD.md) uses classical abc from OpenAI Math. This controls the periodic alternatives in the word problem. It leaves the existence of an infinite orbit avoiding squarefree values open.

## Six entries or signed differences in a prime chain

Fix $k$ and take $k+1$ transitions in the quintic boxes of [R2.H2.R3](https://github.com/lefttosolve2/open-math-agents/pull/265550) with $N\ge256$. The [polynomial theorem](SigmaRankAll.lean#L1945) gives one nonzero rational polynomial in six variables depending only on $k$. It vanishes on every six differences of elements of

$$\{0\}\cup\{q_i,a_i,a_i q_i^2:0\le i\le k\}.$$

The [special case for consecutive differences](SigmaRankAll.lean#L1995) lets each coordinate independently be a difference of bases or a difference of cofactors, at any edge before the last. It allows nonadjacent edges. The proof uses no small-coefficient assumption. The polynomial and degree bound are existential. This leaves the sublinear bound on the number of pairs in H2 open.

See the [proof outline](RANK.md) for the dimension estimate, the simultaneous critical case and the uniformity argument.

## Separation of the two prime factors within a term

[The new estimate](SigmaCubicsAll.lean#L1696) concerns the two factors **within** each $a_i q_i^2$. Suppose $q_i$ are prime, $q_1,a_1$ are odd, $3\nmid q_1$, and the two row equations hold. If for each $i=0,1,2$ there are integers $v,b$ between $1$ and $B$ such that $|v q_i-b a_i|\le B$, then $q_0\le(32B^2)^C$ for an absolute $C$. The choices of $v,b$ can vary with $i$. The $a_i$ must be positive, and they can be composite.

In the [quintic boxes of R2.H2.R3](https://github.com/lefttosolve2/open-math-agents/pull/265550), [quintic_gap](SigmaCubicsAll.lean#L1765) therefore produces a single term where **all** these small rational multiples are separated. In particular, at least one of the three differences $|q_i-a_i|$ exceeds $B$ whenever $N\ge (32 B^2)^C$ and $B\ge1$.

See the [argument](CUBICS.md) and the [reproduction instructions](#reproduction). This estimate uses the external relative Jacobian theorem. The exponent is existential. The chain problem for unrestricted ratios remains open.

## Two affine relations between consecutive square bases

[The two-step estimate](ratios/README.md) allows each pair of bases to have its own rational slope and translation, with integer coefficients bounded in absolute value by $B$. Under the middle entry conditions in R2.H2.R3, the first base satisfies $q_0\le 4608B^{11}$ or $q_0^2\le 96B^6(a_0+1)$. See [the bound](ratios/SigmaRatioAll.lean#L554) and the [standalone checker](ratios/check.py).

## Four offsets of moving square factors

[The four-step bound](offsets/README.md) applies to the prime equations in the quintic boxes of R2.H2.R3. If all four offsets of the square bases have size at most $R$ and the first other factor is at most the cube of the first base, then the first base is at most $(6R)^{15}$. [Lean source](offsets/SigmaOffsetAll.lean#L707) and [standalone checker](offsets/check.py) use Mathlib alone.

## Recurrence of finite cofactor words

[The independent Mathlib proof](words/README.md) shows that a nonperiodic uniformly recurrent word extracted from good stretches of an R2.H2 counterexample must have disconnected extension graphs at unbounded lengths. It also gives finite tests on repeated blocks. This proof has [its own checker](words/check.py) for Lean 4.33.1 and 4.34.1. The other applications below share a separate verification bundle.

## Cubefree intervals for R2.H2

[**SigmaUltralog.algebraic_blocks**](SigmaUltralogCatalogAll.lean#L953) uses the exact unitary-divisor hypothesis of R2.H2. Start at any time $j$ and denote the successive iterates there by $x_0,\ldots,x_k$. Suppose none is a square and no prime cube divides any of them. Up to index $k-1$ assume at most $d+1$ distinct prime factors at each step. Then

$$u_i=x_i/\operatorname{rad}(x_i),\qquad x_i=u_i^2p_i,$$

where $u_i$ is squarefree, $p_i$ is prime and coprime to $u_i$, and $p_i\equiv1\bmod3$. For every positive integer $a$ there is a finite list of polynomials depending only on $k,d,a$. Whenever

$$\left(\prod_{i=0}^{k}u_i\right)^a\ge x_0^{a+1},$$

one of those polynomials specializes to a nonzero polynomial with root $p_0$. The parameters are the primes of $u_i$ in increasing order and their squares for $0\le i< k$, with unused slots filled by ones. This does not require any primality assumptions on the $u_i$. The proof shows that no prime appearing in any $u_i$ divides any of the divisor sums $\sigma(u_j^2)$ on the interval. The theorem leaves both the exceptional families and the existence of such intervals open.

### General cofactors and common divisors

[**catalog_bound**](SigmaUltralogCatalogAll.lean#L503) applies to $x_i=c_i p_i$ through $x_k$, with $x_{i+1}+1=\sigma(x_i)$ for $i<k$. Here $c_i,p_i$ are positive. For $i<k$, $p_i$ must be prime and coprime to $c_i$, which has at most $d$ distinct prime factors with **arbitrary exponents**. Set

$$D=\prod_{i=1}^k c_i,\qquad G=\gcd\left(D,p_0\prod_{i=0}^{k-1}\sigma(c_i)\right).$$

For each positive integer $t$, outside a finite list of polynomial conditions as above,

$$D^t\le x_k G^t \operatorname{rad}\left(p_0\prod_{i=0}^k c_i\right)^t.$$

The parameters now list each distinct prime of $c_i$ with its full prime-power part, for $i<k$. The identity $(r-1)\sigma(r^e)=r\cdot r^e-1$ gives a formula of bounded depth even when $e$ is large. [word_reduced](SigmaUltralogCatalogAll.lean#L373) first cancels the common factors of the rational slope. When $c_i=u_i^2$, [catalog_square](SigmaUltralogCatalogAll.lean#L567) gives $(\prod u_i)^t\le x_k(Gx_0)^t$ outside the same type of exceptional set.

## Prime squares of unrestricted size

[**SigmaUltralog.rows_force**](SigmaUltralogAffineAll.lean#L1567) gives a finite list of polynomial constraints for the following part of the odd system. Fix $k>0$. Write $x_i=q_i^2p_i$ for $0\le i\le k+1$ with $p_i\equiv 1\bmod 3$. Through index $k$ the factors $p_i,q_i$ are distinct primes and $x_{i+1}+1=\sigma(x_i)$. Suppose

$$x_i\le q_i^k\qquad(0\le i\le k).$$

Then $p_0$ is a root of a polynomial in $X$ from a **finite family depending only on $k$**, after substituting $q_0,\ldots,q_{k-1}$ into the coefficients. The coefficients are rational polynomials in these $k$ parameters. The [specialized polynomial is nonzero](SigmaUltralogAffineAll.lean#L154). In particular $q_k$ does not appear in the coefficients. The case $k=3$ applies when $p_i\le q_i$ at each of four successive rows and the extra endpoint has the required residue and shape.

More generally, for each $k$ and $t>0$, [rows_bound](SigmaUltralogAffineAll.lean#L1500) gives a finite family depending on $k,t$. Outside its exceptional set the estimate is

$$\left(\prod_{i=0}^k q_i\right)^t\le 6^k x_0^{t+1}.$$

Indeed $q_i^2+q_i+1$ cannot vanish modulo three because of the next row. Primality then gives $q_i=3$ or $q_i\equiv2\bmod3$. Thus the squares in the downstream product are coprime to $p_0$ and all slopes $q_i^2+q_i+1$. The proof includes repeated square roots and permits $q_i=3$.

[**built_affine**](SigmaUltralogAffineAll.lean#L982) is the main input. Take $y=sx+c$ with $s>0$ and $x$ and the entries of a finite tuple $v$ in $[1,M]$. Build $s,c$ from the tuple, zero and one using bounded-depth addition, multiplication, exact nonnegative subtraction and exact division by a positive integer. If $w\mid y$ and $\gcd(w,sx)=1$, then outside a finite family of polynomial conditions on $x$ over $v$ we have

$$w^t\le M\,\operatorname{rad}\left(wx\prod_j v_j\right)^t.$$

The family depends only on tuple length, depth and $t>0$. If no finite family works, a diagonal ultraproduct makes $x$ transcendental over the parameters. All the constructed coefficients lie in the field they generate. Compare two logarithmic differential bases using the relative Jacobian inequality, replacing $x$ by $y$ at primes dividing $w$. This gains $\log w$ and charges each prime in the joint support once. [word_bound](SigmaUltralogAffineAll.lean#L1095) applies this to a whole interval by composing its affine equations. These estimates leave the exceptional algebraic families to analyze and do not cover all cofactor shapes in R2.H2.

## A uniform finite version

[**SigmaFrequentBase.finite_orbit**](SigmaFrequentBaseWindows.lean#L993) strengthens the long-interval result. For any $B,L$ there is a **single** $K=K(B,L)>0$ that works for every $n>1$ whose trajectory avoids primes. Choose $R,a$ with $a\ge BR$. If each of the $K$ terms in $[a,a+K)$ has a representation $c p^e$ with $1\le c\le B$, $p$ prime, $p\nmid c$, $e\ge1$, then some $L$ consecutive terms of this block have representations $c p$ with $1<c\le B$, $p>R$ prime and $p\nmid c$. There is no condition on factorizations outside this finite interval.

The bound is existential. It is uniform in both the initial exponent and the starting value. In the proof, [patch_cross](SigmaFrequentBaseWindows.lean#L778) bounds the common prime of a close pair by $1+(3B)^{2L}$ when the exponents sum to at least five and the intervening rows are simple. Once that prime is fixed, a repeated state forces a finite arithmetic progression of exponents with a bounded step $t$. The key [finite progression lemma](SigmaFrequentBaseWindows.lean#L97) takes a single witness for each occupied exponent class modulo $t$. Its simple follower has a prime $r$ larger than the cofactor bound and the fixed base $q$. Euler's theorem modulo $(q-1)r$ forces a multiple of $r$ in every sufficiently long progression with this step and class. We can choose that multiple late enough to exceed $Br$, a contradiction. There are only finitely many classes, steps and bases.

## Long intervals with exponent one

[**SigmaFrequentBase.unrestricted**](SigmaFrequentBaseAll.lean#L1016) applies to **every** initial integer $n>1$. Write $x_0=n$, $x_{i+1}=\sigma(x_i)-1$. If no term is prime, then for each positive integer $B$ at least one of these alternatives holds.

1. Infinitely many terms have no expression $c p^e$ with $1\le c\le B$, $p$ prime, $p\nmid c$ and $e\ge1$.
2. For any $L,R,T$, there is a block of $L$ consecutive terms starting after $T$, each of the form $c p$ with $1<c\le B$ and $p>R$ prime coprime to $c$.

The cofactors and primes may change at each step. There is no residue hypothesis. Moreover, [System.long](SigmaFrequentBaseAll.lean#L986) works with *any* fixed choice of representations along a strictly increasing tail. It gives arbitrarily late blocks on which every chosen exponent is one.

Here are the two main steps.

* Mark indices with $e_i\ge2$. If successive marks are at most $L$ apart, [System.cross](SigmaFrequentBaseAll.lean#L835) eventually forces equal prime bases across each gap with $e_i+e_j\ge5$. This uses the estimate for a shifted product of two powers. [System.three_twos](SigmaFrequentBaseAll.lean#L894) and [System.square_jump](SigmaFrequentBaseAll.lean#L913) exclude the remaining pattern in an infinite sequence of short gaps. Thus the prime at every sufficiently late mark is the same $q$.
* [System.fixed_stop](SigmaFrequentBasePure.lean#L628) excludes bounded gaps for this fixed $q$ using only Mathlib. A finite residue of the marked term determines the next cofactor and exponent increment. To see why, compare two intervening paths at a modulus divisible by enough powers of $B!$ and $q$. The small cofactor at each simple step is visible modulo $B!$, and divisibility by $q^B$ detects the next mark. After normalization by the preceding power of $q$, the next marked value is a bounded integer determined by its residue. Repeated states force an arithmetic progression of exponents. A large prime in the first simple follower then divides a later follower by periodicity modulo that prime, in conflict with strict growth and bounded cofactors.

The proof does not exclude an infinite sequence of simple terms with changing cofactors.

## Constant square cofactors

[**SigmaProper.barrier**](SigmaProperAll.lean#L911) concerns a block of $\sigma(c)$ terms with the same square cofactor $c>1$. Suppose all terms have the form $c p_i$ with $p_i>\sigma(c)$ prime and $p_i\equiv1\bmod 12$, and the exact iteration holds between adjacent terms. For an absolute $K$, every factorization $c=m p^e$ with $p$ prime, $e>0$, $p\nmid m$ must satisfy $p^e\le K m^{72}$. In particular this excludes long constant blocks with a disproportionately large prime power in the cofactor.

The file also distinguishes exact iteration from modular simulation. With $s=\sigma(c)$, the relation $c p_{i+1}+1=s(p_i+1)$ can be satisfied modulo any prescribed sequence of positive integers, with arbitrarily large increasing primes $p_i\equiv1\bmod 12$, exactly when $\gcd(c,s-1)=1$, $c+1\equiv2s\bmod12$ and every prime dividing $s-c$ divides $s-1$. Satisfying those congruences alone does not produce an exact trajectory.

The accompanying abc applications include [single-prime estimates](SigmaDominant.lean#L336), [bounds over intervals](SigmaStretchAll.lean#L725), [aperiodicity for square cofactors](SigmaPulseWords.lean#L860), [an orbit estimate](SigmaSquareOrbit.lean#L1389) and [the application of aperiodicity to R2.H2](SigmaPulseAll.lean#L1477).

## What the estimates give

Let $y=\sigma(x)-1$ and let $W(x,y)$ be the product of the primes occurring exactly once in $y$ that do not divide $x$.

[**SigmaUltralog.transfer**](SigmaUltralogAll.lean#L1818) gives the following uniform estimate. Fix integers $k\ge 0$ and $t\ge 1$. There is a positive integer $C=C(k,t)$ such that, whenever

$$
x=m\prod_{j=1}^s p_j^{e_j},\quad
s\le k,\quad
\left(2m\prod_{j=1}^s p_j\right)^C<y,
$$

we have $y^{t-1}<W(x,y)^t$. Here $m>0$, the $p_j$ are distinct primes coprime to $m$, and the exponents are nonnegative integers. Both the primes and the exponents can vary. The cofactor $m$ may have arbitrarily many prime factors.

[**SigmaUltralog.fresh**](SigmaUltralogAll.lean#L1741) uses just $\omega(x)\le k$ and $(2\operatorname{rad}x)^C<y$. The constant is existential.

[**SigmaUltralog.direct**](SigmaUltralogAll.lean#L1911) starts from the hypotheses of [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). If a trajectory never visits a squarefree term, every such step has
$y=p c^2$, with $c>1$, $p\equiv1\pmod{12}$ prime, $p\nmid x$, $\gcd(p,c)=1$, and $(c^2)^t<y$.
The estimate does not force the size hypothesis along an arbitrary trajectory.

## Proof guide

1. Work in an ultraproduct of rational numbers at diverging scale $H$. Elements of height $o(H)$ form a relatively algebraically closed subfield. Apply the [OpenAI relative Jacobian bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean) to a basis of logarithmic differentials, allowing the replacement of one entry independently at each place. [LogBasis.coeff](SigmaUltralogAll.lean#L452) bounds every resulting coordinate when total prime support has negligible logarithmic cost.
2. Choose the basis to include a basis of the differential span of the small field. Its remaining coordinate derivations kill that field. Distinct monomials modulo that field have distinct weights. Differentiating a shortest relation and subtracting a scalar multiple of it gives [algebraic independence](SigmaUltralogAll.lean#L694). Coprime integers of nonnegligible height satisfy the required monomial separation by cancellation in a rational quotient.
3. Put $z_j=p_j^{e_j+1}$. The more general [uniform bound](SigmaUltralogAll.lean#L1554) treats $d(y+1)=a\prod_j(z_j-1)$ for pairwise coprime $z_j>1$ and positive $a,d,y$. For fixed $k,t$, if $B\ge\max(4,a,d,\max_j\operatorname{rad}z_j)$ and $B^C<y$, then $y^t<y(\operatorname{rad}y)^t$. Negligible coordinates are absorbed into $a$. Each remaining chart has logarithmic determinant $\frac{y+1}{y}\frac{z_j}{z_j-1}$. At a prime dividing $y$, one can retain the denominator by choosing an index with unit $z_j$. With a single index, the extra loss is bounded by $\log(a+d)$.
4. [link_sigma](SigmaUltralogAll.lean#L1607) applies multiplicativity and the geometric sum identity. Removing the old support and all repeated prime factors gives the estimate for $W$. The unitary-divisor hypothesis forces the prime in $W$ to be the unique prime of odd multiplicity.

## Recurrent words of square cofactors

[**SigmaUltralog.recurrence**](SigmaUltralogRecurrence.lean#L744) starts with the exact hypotheses of R2.H2. If no iterate is squarefree, write each term as $x_i=c_i p_i^{e_i}$, with $c_i>1$ a square, $p_i$ an odd prime coprime to $c_i$, and $e_i>0$. Such choices exist. The conclusions below hold for every such choice.

Call a tail recurrent when each of its finite prefixes occurs again later. There is no bound on the delay. This includes nonperiodic words.

* If the labels $(c_i,\mathbf{1}_{e_i\ge 2})$ form a recurrent tail, all its exponents are one. For each $i$ on that tail, $p_i$ divides $\sigma(c_j)$ for some $j\ge i$, so the cofactors are unbounded.
* If just the $c_i$ form a recurrent tail, every finite prefix has arbitrarily late copies with all exponents one. All original cofactors are odd and both $p_i$ and $e_i$ are one modulo twelve. If the cofactors are bounded, exponents at least sixteen occur infinitely often.
* More precisely, for every $i$ in the second case, some $j,k\ge i$ satisfy $c_j=c_k$ and $x_{j+1}\equiv x_{k+1}\pmod{p_i}$ while $x_j\not\equiv x_k\pmod{p_i}$. If $p_i$ divides no later cofactor sum, this requires an index $h\ge i$ with $p_h\ne p_i$, $e_h\ge13$ and $\sigma(p_h^{e_h})\not\equiv p_h^{e_h}+1\pmod{p_i}$.

[The finite-state argument](SigmaUltralogRecurrence.lean#L68) lifts recurrence through transitions that can be read backwards uniquely. This works even when the next state is not determined by the current state and label. [The bound on powerful visits](SigmaUltralogRecurrence.lean#L350) gives at most two such visits in sufficiently late copies of any fixed block. Applying it to a block containing three disjoint occurrences of a given prefix yields [a copy with all exponents one](SigmaUltralogRecurrence.lean#L371). This proof leaves nonrecurrent words and the indicated recurrent alternatives open.

## Reproduction

The checker compiles the listed files as separate modules in the order in [applications.json](applications.json). The first three contain the estimates for [three squared prime visits](SigmaVojtaAll.lean#L1136), [two visits of total exponent at least five](SigmaVojtaContinuation.lean#L1135) and [bounds on powerful visits](SigmaVojtaOrbit.lean#L1434). Each later proof imports its prerequisites explicitly. Some files are self-contained versions of the same argument. In particular, SigmaFrequentBasePure can be checked directly with Mathlib and its contents are included in SigmaFrequentBaseAll. Use the provided imports when working with these files separately.

Use Lean 4.34.1 at commit **5045d0056413266e57c625dcd7c365b10e377c52**, [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) with its cache or build products, and the [OpenAI Math checkout at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). Pass the directory containing OAI and the actual Lean binary. The checker uses a temporary build directory.

~~~sh
python3 -u replay.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~

The checker verifies the file digests, rebuilds 916 OAI modules from source, compiles the 2627 application modules with warnings as errors, compares the printed axiom sets with the files under [checks](checks), [ratios](ratios/axioms.txt), [words](words/axioms.txt) and [three-minima](three-minima/axioms.txt), and runs leanchecker on the dependency modules and each application. It checks the exact module sets reported by leanchecker. The Lean source hashes are recorded in [applications.json](applications.json) and [sources.json](sources.json). The [OpenAI Math license](LICENSE.OAI) and source attributions accompany this material. The [previous verification record](checks/replay-quintic.log) lists the first 1915 applications. The [next record](checks/route.log) covers the next 36 applications and [the balanced block record](checks/heavy.log) covers 16. The [fourth-power and distinct triple record](checks/trio.log) covers the next 96. The remaining modules include the polynomial-height and mixed-transition results linked above. Use `--target SigmaQuintEventual` for the 1835 applications needed by the near-quintic theorem. The earlier logs cover smaller sets of applications.
