# A uniform plane curve for proportional base differences

[Theorem `SigmaMirror.direction`](SigmaMirrorAll.lean#L2264). Fix a natural number $r$. There is a length $k>0$ for which the following holds. Fix a rational subspace $V$ of dimension less than $r$ in $2k$ coordinates and a rational direction $h$ of length $k$. Consider all chains of distinct primes within each pair $(q_i,a_i)$ with $0\le i\le k$ satisfying

$$q_i\equiv 2\pmod 3,\qquad N<\min(q_i,a_i),\qquad a_i q_i^2\le N^5,$$
$$a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1).$$

Suppose their [records](SigmaMirrorAll.lean#L2046) of successive differences of both primes lie in $V$ and each list of differences of $q$ is a scalar multiple of $h$. The scalar and $N$ may vary from chain to chain. **One nonzero polynomial in two variables over the rationals of total degree at most $k$ vanishes at every initial pair $(q_0,a_0)$.** No height bound on the coefficients of $V$ or $h$, congruence on $a_i$, or separation between chains is required.

Only the base differences are required to be proportional. The cofactor differences can have any fixed finite rank. The [rank-one bound](RANKONE.md) applies when the entire record is proportional. The present theorem gives no count of integer points on the resulting curve. It leaves open the packing problem in [the H2 branch](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R1.H3.R1.H2) and the termination conjecture.

## Proof

Write $q_i=(s-u_i)/b$ with $u_0=0$ and $u_{i+1}=u_i-h_i$, and let $\Phi(x,b)=x^2+xb+b^2$.

1. [Homogeneous obstruction](SigmaMirrorAll.lean#L825). Over an ordered coefficient field $K$, let $s$ be transcendental and $b\ne0$. For $u_i\in K$ of infinite range, there is no nonvanishing sequence $C_i$ of finite linear rank over $K$ such that
   $$C_{i+1}(s-u_{i+1})^2=C_i\Phi(s-u_i,b).$$
   Stabilize the tail spans and normalize. Adjoin a primitive cube root $z$ of unity. [Specialize](SigmaMirrorAll.lean#L14) $s-zb$ at a shift $u_i$ while preserving a prescribed nonzero element in a finite-type domain. Some later $s-u_j$ has to vanish there, or the recurrence kills the whole tail. [Conjugation on this fiber](SigmaMirrorAll.lean#L254) transports relations by $(s,b,z)\mapsto(s,z^2b,z^2)$. Do the same with $z^2$. A dependence of a late row on previous ones now forces the product of the preceding factors $\Phi(s-u_i,w b)$ to vanish at $s=u_j$ for all $w=1,z,z^2$. [At a suitable such point](SigmaMirrorAll.lean#L592) one of the three rotations of $b$ is a nonzero scalar, which is impossible by positivity.
2. [Affine recurrence](SigmaMirrorAll.lean#L1252). If the actual cofactors have finite linear rank, then $b$ is algebraic over $K(s)$ and all $a_i$ lie in $K(s,b)$. A linear functional over $K(s,b)$ killing $1$ would otherwise give the homogeneous obstruction. If $b$ were transcendental, propagate a common denominator of the cofactors as rational functions of $b$. A pole gives a homogeneous recurrence on the numerators. With no pole the degrees grow by two at each step.
3. [Simultaneous uniformity](SigmaMirrorAll.lean#L1808). If no uniform degree and length worked, sample arbitrarily long counterexamples in an ultrafilter avoiding all equations of bounded degree, including those whose coefficients vary with the length. The initial pair becomes [algebraically independent](SigmaMirrorAll.lean#L1428) over the field of functions of the length. Prime cancellation recovers $q_0$ from $s$ and the prescribed direction. Thus $s$ is transcendental. The affine recurrence makes both initial entries algebraic over $K(s)$, a contradiction.
4. [Prime chains](SigmaMirrorAll.lean#L2001). A triple of consecutive bases determines its first cofactor modulo the product of the last two squared bases. This modulus exceeds the size bound on the cofactor. Since $a_i q_i^2$ strictly increases, the triples cannot repeat, ensuring infinitely many shifts in the limit. The cofactor rows lie in the dual of $V\times\mathbb Q$ by summing their successive differences.

## Verification

The standalone [Lean file](SigmaMirrorAll.lean) imports only Mathlib. The [checker](check-mirror.py) validates the digest, compiles with warnings as errors and both implicit options disabled, compares all [125 axiom reports](checks/SigmaMirrorAll.axioms.txt) and runs `leanchecker` in a new temporary directory. It needs a built Mathlib checkout matching the toolchain.

```sh
python3 check-mirror.py --lean "$(lean --print-prefix)/bin/lean" --mathlib /path/to/mathlib --packages /path/to/.lake/packages
```

The same source passed with [Lean 4.33.1](checks/mirror-4.33.1.log) and [Lean 4.34.1](checks/mirror-4.34.1.log). Each log includes the Mathlib revision and source SHA-256.
