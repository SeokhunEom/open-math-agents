# Long segments on arbitrary moving plane curves

For each fixed $n$ there is a length $L>0$, independent of the scale and coefficients, with the following property. Let $N$ be sufficiently large, and let $Y_N(q,a)$ be any nonzero integer polynomial of degree less than $n$ in each variable. There is [one set of exact pairs](SigmaAtlasAll.lean#L1194)
$$
S\subseteq\{(q,a)\mid Y_N(q,a)=0\},\qquad |S|^{25}\le N^{24},
$$
meeting every segment as follows.

* Rows consist of primes $q_i,a_i>N$ with $a_i q_i^2\le N^5$.
* Consecutive rows satisfy $a_{i+1}q_{i+1}^2+1=(a_i+1)\Phi(q_i)$, where $\Phi(q)=q^2+q+1$.
* Starting at $j$, the $L$ input rows lie on the equation. The chain includes the output at $j+L$, and $q_{j+1},q_{j+2}$ are both $2\bmod 3$.

The hit occurs at $j\le i<j+L$. The list is common to all starting positions, all ambient lengths and all chains. The cofactor has no residue condition. There is no height restriction on $Y_N$.

## Proof

Write $B=\lfloor N^{1/24}\rfloor$, so $B^{24}\le N\le B^{25}$ for large $N$. The smaller prime $t$ is at most $B^{42}$ since $t^3\le N^5$. The bounds for $q,a$ are $B^{50},B^{75}$ respectively. Apply the [moving curve estimate](MOVING.md) to each ordering of the primes. With at most $2B^{23}$ exceptions, [either](SigmaAtlasAll.lean#L372) the minimum belongs to a fixed set $V$ of at most $2n$ values or the pair lies on one of at most $2n$ graphs
$$
(q,a)=(t,P(t)),\quad\deg P\le3,\qquad
(q,a)=(P(t),t),\quad\deg P\le2.
$$
The polynomials are rational. Include all constant coordinates in a larger set $W$ of at most $6n$ values.

### A sieve going backwards

For a given graph and prime $p>N$, at most [$6(B^{18}+1)$ inputs](SigmaAtlasAll.lean#L254) can have next state divisible by $p$. On the graph the next state equals $H(t)J(t)-1$ where $H$ is $\Phi$ or $X+1$, and $J$ is $P+1$ or $\Phi(P)$ respectively. Take the least positive integer $d$ with $G=dJ$ integral. Then
$$
H G-d\ne0\quad\text{in }\mathbb F_p[X].
$$
Indeed if $G$ reduces to zero then [$p$ does not divide $d$](SigmaAtlasAll.lean#L60) by minimality. Otherwise the product has positive degree since $H$ stays nonconstant. Every such input gives a root, even when $p$ divides the denominator. There are at most six roots, each with at most $B^{18}+1$ representatives.

Take the union over the graphs and $p\in W$ with $p>N$ prime. Off this list a graph row cannot be followed by a row having either coordinate in $W$. Also remove the list for [three consecutive minima in $V$](SigmaAtlasAll.lean#L554), at a cost of at most $B$ pairs per triple by the [inverse theorem](three-minima/SigmaThreeMinAll.lean#L917). At least one of the first three minima must now be free. [Induction](SigmaAtlasAll.lean#L599) shows every row from index three onwards, up to the last input, lies on a graph with both coordinates nonconstant.

### Degrees of the state polynomials

On a remaining graph the state and output polynomials have the same degree, in $\{3,4,5\}$. Outside $2B^{23}$ inputs per ordered pair of graphs, the [separated polynomial bound](SigmaTurningAll.lean#L453) gives an exact identity of the output polynomial with the next state polynomial composed with a parameter change matching the two samples. Since $5<2\cdot3$, the change is [affine](SigmaAtlasAll.lean#L754) and the state degree stays constant.

In degree three both coordinates are affine. Transporting a nonzero parameter direction twice contradicts the [integral obstruction](SigmaAtlasAll.lean#L869) for two transitions. Degrees four and five give a [nonlinear walk](SigmaAtlasAll.lean#L912) of uniformly bounded length by the [return argument](TURNING.md). Choosing the segment length four larger than this threshold finishes the proof. The total loss is at most $C(n)B^{23}$. Raising to the power 25 and taking $B\ge C(n)^{25}$ gives $B^{576}\le N^{24}$ as required.

## From exact pairs to a common list of differences

Unique factorization makes the next pair unique whenever it exists, so [signed differences](SigmaAtlasAll.lean#L1269) cost no additional entries. One may also choose a family of at most $N^{1/50}$ such equations at each scale. A segment can choose its own member. The [union bound](SigmaAtlasAll.lean#L1311) gives at most $N^{49/50}$ signed differences.

The [conditional application](SigmaAtlasAll.lean#L1375) has the exact H2 conclusion of [R2.H2.R3](https://github.com/lefttosolve2/open-math-agents/pull/265550). The [remaining hypothesis](SigmaAtlasAll.lean#L1366) is that, for a common degree bound and each desired segment length, all sufficiently long admissible chains contain such a segment on one member of a common family. The existence of these families is open. This application does not settle the separate growth question H1.

## Reproduction

The [standalone checker](check-atlas.py) uses an empty build directory, verifies the five source hashes, compares 331 + 48 + 101 + 57 + 50 axiom reports and runs the kernel checker on each module.

~~~sh
python3 check-atlas.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/built/mathlib
~~~

If needed add `--packages /path/to/project/.lake/packages`. See [Lean 4.33.1](checks/atlas-4.33.1.log), [Lean 4.34.1](checks/atlas-4.34.1.log), and the [full research replay](checks/replay-atlas.log).

The optional [catalog audit](checks/SigmaAtlasAudit.lean) additionally imports the merged reductions for [R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos409.erdos_409.variants.sigma_termination.R2.lean) and [R2.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.lean). It checks the equality of the local and upstream targets by reflexivity and applies the conditional theorem directly to the upstream definition. The [audit log](checks/atlas-catalog.log) lists both source hashes and all three kernel replays on Lean 4.33.1.
