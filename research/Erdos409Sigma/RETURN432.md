# A two-step return modulo 432

Consider a run of prime pairs $(q_i,a_i)$ for $0\le i\le k$, with $q_i\ne a_i$, $q_i,a_i>N\ge2$ and $x_i=a_i q_i^2\le N^5$. The transition is
$$
x_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
Assume $q_i\equiv2\pmod3$ throughout and $a_i\equiv1\pmod{12}$ for $i<k$.

## On a quartic walk

Suppose the samples come from a polynomial walk of total degree four as specified by [SigmaShearwater.quartic](SigmaShearwaterCore.lean#L222). Then
$$
x_{i+2}\equiv x_i\pmod{432}\qquad(0<i,\ i+4<k).
$$
If $0<i$ and $i+5<k$, [SigmaShearwater.rows](SigmaShearwaterCore.lean#L276) also gives $q_{i+2}\equiv q_i\pmod{36}$ and $a_{i+2}\equiv a_i\pmod{72}$.

The one-step increment is $(q_i+1)(a_i+q_i)$. Modulo 9 one has $x_i-1\equiv a_i+q_i$, and the increment vanishes. Hence
$$
x_{i+2}-x_i\equiv(q_i+q_{i+1}+2)(a_i+q_i)\pmod{27}.
$$
Each factor is divisible by 3. The two cases for the affine slopes modulo 3 force at least one factor to be divisible by 9, by [choices](SigmaShearwaterCore.lean#L115). On the other hand the odd bases agree modulo 4 at neighboring interior rows, and the cofactors are 1 modulo 4. Applying the transition twice gives [divisibility by 16](SigmaShearwaterCore.lean#L176). The two divisibilities combine by coprimality. The base congruence modulo 36 then permits cancellation modulo 72 since the bases are units there.

## A test for runs with three marked rows

Fix $m,n\ge0$ and $d\ge32$. For every sufficiently large $N$ and any list $D$ of nonzero integer polynomials in two variables of degree less than $n$ in each variable, with $|D|^{12d}\le N$, [SigmaShearwater.signed](SigmaShearwaterAll.lean#L132) gives a set $E\subseteq\mathbb Z^2$ with $|E|^{6d}\le N^{6d-1}$.

Consider any window from $j$ through $j+m+11$ with the indicated residues. Suppose each of its first three pairs is on a curve from $D$. One of the following holds.

* For some $j\le i\le j+2$, the signed difference $(q_{i+1}-q_i,a_{i+1}-a_i)$ belongs to $E$.
* The [quartic size bounds](SigmaShapeBoundsAll.lean) hold from $j+3$ through $j+3+m$. All three return congruences above hold at each of these indices, and $x_i\bmod5$ changes at most four times in the $m+7$ transitions starting at $j+2$.
* The [quintic size bounds](SigmaShapeBoundsAll.lean) hold on the same interval, with at most seven changes modulo 5 over the same transitions.

In the quartic case the size bounds include $a_i^d>N^{2d-4}$ and $x_i^d>N^{4d-8}$. In the quintic case they include $x_i^d>N^{5d-8}$.

[of_concentration](SigmaShearwaterAll.lean#L180) gives the signed hitting assertion SigmaAtlas.H2 if a bounded window with three marked rows avoiding both size-and-residue alternatives can be forced uniformly. This concentration hypothesis is open. The result leaves [Erdős 409 R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) open.

## Reproduction

Use a built Mathlib checkout matching each Lean binary. The core needs Mathlib alone. For the signed test use the OpenAI Math source version described in [the reproduction instructions](README.md#reproduction).

~~~sh
python3 check-return432-core.py --lean /path/to/lean-4.33.1/bin/lean --mathlib /path/to/mathlib4
python3 check_return432.py --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The [core log](checks/return432-core-4.33.1.log) and [signed test log](checks/return432.log) record separate builds and kernel replays. The source hashes and expected reports for the two new modules are in [return432.json](return432.json).
