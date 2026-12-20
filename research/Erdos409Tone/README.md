# A uniform length bound for linearly recurrent prime chains

[**SigmaTone.fixed**](SigmaTonePaper.lean#L4382) is a standalone Lean theorem motivated by [the divisor-sum variant of Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). It imports only Mathlib.

Fix positive orders $r,s$ and any natural number $D$. Take two sequences of primes $a_0,\ldots,a_L$ and $q_0,\ldots,q_L$ in $(N,N^D]$ satisfying

$$
a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1),\qquad 0\le i<L.
$$

Suppose each sequence follows a homogeneous rational linear recurrence of its given order. Thus $a_{i+r}=\sum_{j<r}c_j a_{i+j}$ whenever $i+r\le L$, and similarly for $q$ with order $s$. Then **$L\le M(D,r,s)$**. The coefficients may vary with the chain. There is no congruence or distinctness assumption. In Lean the two orders are written as $d+1$ and $b+1$.

The proof gives no numerical value of $M$. General prime chains have no assumed recurrence. Proving that they meet small lists of differences, or proving that the divisor-sum iteration reaches a prime, requires further work.

## Proof outline

1. A family with unbounded $L$ has unbounded scale by strict growth. In a rational ultrapower along such a family, the two sequences have finite-dimensional shift spans. Let $E$ consist of the rational germs of multiplicative height $N^{o(1)}$.
2. On the shift span of either sequence, take a basis of shifts and an invertible square evaluation matrix $B$. If $T$ represents the shift, then for any fixed natural $c,k$, the entries of $B(cI-T)^k$ are integer combinations of the original terms. They have size $O_{c,k}(N^D)$. Thus $\det B\cdot\det(cI-T)^k$ is an integer of bounded polynomial size with exponent independent of $k$. Exact growth of rational height under powers gives $\det(cI-T)\in E$. Interpolation puts the [characteristic polynomial over $E$](SigmaTonePaper.lean#L3146).
3. In a common finite Galois splitting field, discard a finite transient and decompose each sequence into generalized shift eigenvectors. Assign multiplicative weights to the eigenvalues in a totally ordered group. At each time sum the values at each weight. This respects the chain equation in the group algebra by independence of generalized eigenspaces and the product rule for differences.
4. If both top weights are at least one, the top weight of $a q^2$ is nonincreasing and eventually constant. If the constant exceeds one, its coefficient obeys a precise [one-step identity](SigmaTonePaper.lean#L2161). For a coordinate with weight greater than one the top factor is unchanged. For a coordinate at weight one, replace the top factor $x$ by $x+1$ or $y^2$ by $y^2+y+1$ as appropriate.
5. First weight an eigenvalue by the list of ratios of its conjugates to itself, taken modulo torsion. This group admits a compatible total order. Galois symmetry and the product over conjugates force each top weight to be at least one, with equality only for a support concentrated at one. In the valuation ring obtained from the convex hull of $E$, both original coordinates have value greater than one. A persistent positive leading weight would have successive coefficient ratios congruent to one modulo the maximal ideal. Each annihilating factor $S-\lambda$ preserves that property, since $\lambda$ is algebraic over $E$ and different from one. This is impossible. Thus every contributing frequency has a positive power in the rational ultrapower.
6. At any valuation where both sequences always have unit values, the contribution at unit weight is itself a unit on a tail. This follows by induction on the linear factors, separating unit from nonunit frequencies. Now a leading weight above one has coefficients of nonincreasing valuation, incompatible with annihilation by growing frequencies. Using the inverse weights in step 5's leading-term argument eliminates shrinking frequencies too. See [Links.core](SigmaTonePaper.lean#L2762).
7. A rational germ whose square differs from one is detected by a moving prime. Below $N$ both prime sequences are units. At or above $N$ the valuation ring contains $E$ and hence every nonzero element algebraic over $E$ is a unit. Extending the valuation to the splitting field proves that the rational power in step 5 must be $\pm1$. This gives [quasipolynomiality](SigmaTonePaper.lean#L3534).
8. Newton expansion supplies finite polynomial tables of a common period. The [translated-prime argument](SigmaTonePaper.lean#L396) rules out such tables by comparing degrees and the next coefficients around the cycle, using prime values to constrain the slopes of affine factors. See [the ultrapower contradiction](SigmaTonePaper.lean#L4196) and the final compactness argument.

## Verification

The same source compiled and passed independent kernel replay with both of the following environments.

* Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
* Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`

With the matching toolchain selected and Mathlib on the Lean search path, run these commands from this directory.

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SigmaTonePaper.olean SigmaTonePaper.lean
leanchecker --verbose SigmaTonePaper
```

The final axiom list is `[propext, Classical.choice, Quot.sound]`. Source SHA-256 is `9e8d1a7de26c79665d6f409067078143a83c6a4c20194dada70af175a94680d7`. This is supplementary research, independent of the upstream acceptance process.
