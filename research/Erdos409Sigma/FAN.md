# A common curve for base rank at most two

[**SigmaFan.planes**](SigmaFanAll.lean#L3267). For every natural number $r$ there is an integer $k>0$ with the following property. Fix any two rational linear subspaces $V,W$ of $\mathbb Q^{k+1}$ with dimensions at most $2,r$ respectively. Consider all prime pairs $(q_i,a_i)$ for $0\le i\le k$ with the following conditions.

* $q_i\ne a_i$, $q_i\equiv 2\pmod3$, $q_i,a_i>N$ and $a_i q_i^2\le N^5$.
* $a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1)$ for $i<k$.
* $(q_0,\ldots,q_k)\in V$ and $(a_0,\ldots,a_k)\in W$.

**There is one nonzero rational polynomial $P$ of total degree at most $k$ with $P(q_0,a_0)=0$ for all these chains.** The same polynomial works for all $N$. There is no bound on coefficient heights and no congruence on the cofactors. The [difference version](SigmaFanAll.lean#L3285) replaces the cofactor condition by requiring that the list of both successive differences belong to one rational space of dimension less than $r$.

The [previous theorem](MIRROR.md) applies when the differences of the bases are proportional. The corresponding base space is spanned by the constant vector and a prescribed profile. Here even a plane **without** the constant vector is allowed. The proof gives no effective $k$. Both higher base rank and the count of integer points required in [the packing problem](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R1.H3.R1.H2) remain open.

## How the two-dimensional argument works

Pass to a field of observations in which the scalars $K$ depend on the length of the chain. The words $Q_i,A_i$ denote the observed primes at time $i$. [Prime cancellation](SigmaFanAll.lean#L3048) shows that if two distinct bases have a ratio algebraic over $K$, both bases are in $K$. Indeed an algebraic observation is a scalar, and a ratio of distinct primes specifies both. The [first cofactor is determined](SigmaFanAll.lean#L2970) by three consecutive bases even when the box parameters of two chains differ. Use the larger parameter, two steps of divisibility and strict growth of $a_iq_i^2$. In particular no triple of bases can repeat.

Assume the first base is transcendental over $K$. There are two cases in [the field theorem](SigmaFanAll.lean#L2293).

1. If a base belongs to $K$, every base is affine in the first one. A linear functional over $K(Q_0)$ killing $1$ converts a cofactor outside $K(Q_0)$ into a nontrivial homogeneous solution of finite linear rank. [A dependence on earlier rows](SigmaFanAll.lean#L2079) would make every sufficiently late nonconstant base divide a product of positive quadratics. Hence the bases are eventually constant as functions of the sample. Recovery from a triple and substitution backwards then put the first cofactor in $K(Q_0)$.
2. Otherwise different base values are projectively different. Use coordinates $Q_i=(c_i s+d_i)/b$ with $s$ transcendental over $K$. Select a subsequence of distinct values. [Change coordinates](SigmaFanAll.lean#L2004) so that either the selected lines have slope one, or they eventually avoid each fixed slope and each fixed point. Parallel lines only need a rescaling. Lines through $(x,y)$ require $y\ne0$, and the new parameter is $y/(s-x)$.

### Varying slopes

Write $f_i=c_i s+d_i$, $\Phi(X,B)=X^2+XB+B^2$. The key [homogeneous obstruction](SigmaFanAll.lean#L1295) rules out a sequence of nonzero elements $C_i$ of finite linear rank satisfying
$$
C_{i+1}f_{i+1}^2=C_i\Phi(f_i,b).
$$

A [specialization lemma](SigmaFanAll.lean#L684) allows us to impose $t=c_i s+d_i$ in a finite type domain while keeping any prescribed nonzero witness nonzero. For the lines escaping slopes and points, project to the affine plane with coordinates $(s,t)$ and apply Chevalley's theorem. In the curve case a nonconstant equation restricts to a nonconstant polynomial on all sufficiently late lines. Indeed, [constant restrictions on two nonparallel lines agree at their intersection](SigmaFanAll.lean#L602). This would put all such exceptional lines of different slopes among the finitely many components of one level set. The excluded points on a curve are also finite.

Apply the lemma with $t=zb$ for both primitive cube roots of unity $z$. After stabilizing tail spans, a zero of a numerator forces a zero of a denominator. The latter gives $s$ a scalar value. Conjugation on these fibers transports all relations by $(s,b,z)\mapsto(s,z^2 b,z^2)$. Clearing a late dependence and specializing at an affine root then forces [three rotated products to vanish](SigmaFanAll.lean#L1111) where at least one is nonzero.

As in the proportional case, this obstruction eliminates cofactor poles and proves that [the scale is algebraic over $K(s)$](SigmaFanAll.lean#L1721) and each cofactor belongs to $K(s,b)$. Thus the first two primes are algebraically dependent. Finally a [sample avoiding all equations of bounded degree](SigmaFanAll.lean#L3169) converts that conclusion into a [uniform finite statement](SigmaFanAll.lean#L3207).

## Checking the proof

The [standalone source](SigmaFanAll.lean) imports only Mathlib. Use a built checkout matching the selected Lean toolchain.

```sh
python3 check-fan.py --lean "$(lean --print-prefix)/bin/lean" --mathlib /path/to/mathlib --packages /path/to/.lake/packages
```

The [script](check-fan.py) verifies the source digest, builds with warnings as errors and both implicit options off, compares the [181 axiom reports](checks/SigmaFanAll.axioms.txt), and runs `leanchecker` in a clean build directory. The [Lean 4.33.1 log](checks/fan-4.33.1.log) and [Lean 4.34.1 log](checks/fan-4.34.1.log) include both Mathlib revisions.
