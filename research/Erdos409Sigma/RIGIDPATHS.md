# From three marked rows to rigid paths

Fix $K\ge 3$, $h\ge 5$, and $n$. For all sufficiently large $N$, take any family $\mathcal D$ of at most $N^{1/(12h)}$ nonzero integer polynomials of degree less than $n$ in each of two variables. Coefficients may vary with $N$, without any height restriction. A row is marked if some equation in this family vanishes on it. Different rows may use different equations.

Consider transitions between rows of primes $q_i,a_i>N$:
$$
a_iq_i^2\le N^5,\qquad a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1).
$$

The [family theorem](SigmaRigidPathsAll.lean#L1044) gives three common lists.

* $V$ contains at most $2n|\mathcal D|$ possible minima.
* $J$ contains at most $N^{47/48}$ exact pairs.
* $L$ contains at most $N^{1/(3h)}$ polynomial paths of length $K$.

For a segment of $K$ transitions with just the **first row marked**, its initial pair belongs to $J$, its minimum belongs to $V$, or it follows a path in $L$. There are no residue restrictions.

For $K+2$ transitions with the **first three rows marked** and $q_1,q_2$ both $2\bmod 3$, there is some $0\le i\le2$ such that $(q_i,a_i)\in J$ or the $K$ transitions starting at $i$ follow a path in $L$. There is no exceptional list of minima in this conclusion. No marks are required after index two.

## What the remaining paths look like

The same $t=\min(q_i,a_i)$ describes the entire segment. For $0\le j\le K$ we have
$$
(q_{i+j},a_{i+j})=(Q_j(t),A_j(t)),\qquad
A_{j+1} Q_{j+1}^2+1=(A_j+1)(Q_j^2+Q_j+1)\quad(j<K),
$$
where the second equality holds identically in $\mathbb Q[X]$. The degree $2\deg Q_j+\deg A_j$ is preserved. There are just two [possibilities](SigmaRigidPathsAll.lean#L711).

1. In degree four every $(Q_j,A_j)$ has degrees $(1,2)$. Write $a=P_j(q)$ by inverting $Q_j$. The normalized quadratic charts have strictly increasing vertex invariant as in [the turning argument](TURNING.md). No two such charts agree, even at nonconsecutive positions.
2. In degree five each degree pair is $(1,3)$ or $(2,1)$. No two occurrences of $(2,1)$ are adjacent. Each adjacent pair of rows includes a cubic cofactor chart.

The individual normalized charts may vary with the position. The theorem leaves the existence of long paths of these two kinds open. A separate problem is to force the three initial marks somewhere along each sufficiently long chain.

## Proof

Write $B^{24}\le N\le B^{25}$ with $B$ tending to infinity. Then every smaller prime is at most $B^{42}$. First take a [single graph](SigmaRigidPathsAll.lean#L779) in this smaller prime, $q=X$ and $\deg a\le3$ or $a=X$ and $\deg q\le2$. Use [continuation](CONTINUATION.md) to obtain exact polynomial trajectories. We must still address constant coordinates in later rows.

For a frame $(Q,A)$ and a prescribed prime $p>N$, [sieve the inputs](SigmaRigidPathsAll.lean#L179) where the next state is divisible by $p$. Assume $t\le B^{42}$ and some nonconstant coordinate has value at most $B^{42}$. Clear the denominator of each polynomial minimally. If $p$ divides this denominator its numerator gives a nonzero modular polynomial vanishing at the sample. Otherwise reduce both polynomials faithfully. If the output is nonzero modulo $p$, each root contributes at most $B^{18}+1$ parameters. If the output vanishes identically, the product
$$
(\overline A+1)(\overline Q^2+\overline Q+1)=1
$$
forces both reduced coordinates to be constant. In this case the small coordinate lies in one residue class, and each possible integer value has at most its original degree many preimages. In all cases the parameter count is at most $(2\deg Q+\deg A)(B^{18}+1)$.

At the first occurrence of a constant coordinate after the initial row, its value is one prescribed prime for all realizations of this path. The preceding row has a nonconstant small coordinate, since either both vary or it is the initial graph. Take the union over paths. [This costs](SigmaRigidPathsAll.lean#L401) at most $N^{7/8}$ starting pairs including the original exceptions, with at most $N^{1/(6h)}$ paths per graph.

Positive degrees at the next three rows force total degree at least three. Degree three would give [two successive affine transfers](SigmaRigidPathsAll.lean#L454) in the same variable, excluded by the integral obstruction. The weighted degree now forces precisely one linear coordinate at every row, including the first one. [Normalizing](SigmaRigidPathsAll.lean#L658) by it gives a walk to which [the degree four and five results](TURNING.md) apply.

Finally [decompose each plane equation](ATLAS.md). This gives at most $2n$ graphs, $2n$ fixed minima and $2B^{23}$ exceptional pairs per equation. A common union gives the single-mark statement. If all three initial minima belong to $V$, the [inverse result for three minima](three-minima/SigmaThreeMinAll.lean#L917) adds at most $|V|^3 B$ initial pairs. Otherwise start the path at any of the first three rows whose minimum is free. The [union bounds](SigmaRigidPathsAll.lean#L988) absorb both losses.

## Reproduction

The [source](SigmaRigidPathsAll.lean) builds on the preceding work, including the OpenAI Vojta library. See the [38 axiom reports](checks/SigmaRigidPathsAll.axioms.txt), [complete replay on Lean 4.34.1](checks/replay-rigidpaths.log) and [reproduction instructions](README.md#reproduction).
