# Switching rules can depend on the entire prime chain

Let $a_i,q_i$ be primes in $(M,M^d]$ for $0\le i\le L$, with $q_i=2$ modulo $3$, satisfying

$$a_{i+1} q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1),\qquad 0\le i<L.$$

Fix four natural numbers $d,r,j,k$. The theorem [**SigmaPipe.switching**](SigmaPipePaper.lean#L2566) gives a bound $L\le B(d,r,j,k)$ under the following additional hypothesis.

* Choose $k$ primes at most $M$, allowing repetitions. Choose a menu of $j$ pairs of rational affine forms on $2r$ inputs. All [denominators](SigmaPipePaper.lean#L1940) may use only the chosen primes, to arbitrary powers.
* In each pair, the [sum of absolute values](SigmaPipePaper.lean#L2115) of the coefficients of the **first** form, including its constant coefficient, is less than $M^2$. The second form has no such restriction.
* For every $i$ with $i+r\le L$, some pair on the menu sends the preceding frame $(a_i,q_i,\ldots,a_{i+r-1},q_{i+r-1})$ to $(a_{i+r},q_{i+r})$. The choice can switch at every step. Independent choices from two menus can be encoded by their Cartesian product.

The [specification](SigmaPipePaper.lean#L2475) allows both the entire menu and the list of primes to be chosen **after seeing the chain**. In the earlier [fixed-menu theorem](SWITCHING.md), the bound could depend on every coefficient. Here the prime list and coefficients may change with the chain, even with $M$ fixed. No bound on the powers of the denominator primes is needed.

This is supplementary research for [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). Establishing the hypothesis on a sufficiently long subinterval of an arbitrary chain remains open. The argument gives no effective value for $B$.

## Why the parameter change matters

The first ultrafilter $v$ samples prime chains together with starting positions. Arbitrarily long chains force $M\to\infty$ since the integer states increase strictly. The coefficients, constant under translation within a chain, now belong to the field $K=\mathbb Q^{\mathbb N}/v$. A second ultrafilter $u$ samples successively longer repetitions of the chosen rules at shifts $h_m>m$. Even for one denominator prime varying with the sample, boundedness at each fixed time cannot be used directly at the first time of disagreement, which can also vary.

The main valuation input is [SigmaReed.integral](SigmaPipePaper.lean#L1199). Let $p$ be a possibly moving prime and use the corresponding nonarchimedean absolute value on $K$, taking values in $K$. Suppose $A_i,Q_i$ lie in a common finite-dimensional $K$-space of functions of $m$ containing $1$, their germs along $u$ satisfy the cubic equations, and $|A_i|_p=|Q_i|_p=1$ as germs for every $i$. Then on **one set** in $u$,

$$\forall i,\quad |A_i(m)|_p\le 1,\qquad |Q_i(m)|_p\le 1.$$

1. [Countable saturation](SigmaPipePaper.lean#L1243) gives the two [compactness properties](SigmaPipePaper.lean#L222) for moving primes. A finite interpolation argument gives closest points in a subspace with an orthogonal basis. Adjoining the error gives an [orthogonal basis](SigmaPipePaper.lean#L507) of the next space.
2. For an orthogonal basis of germs, give a vector the maximum of the sizes of its coordinates weighted by representative basis sizes at $m$. The specialized norm recovers the original size as a germ. For a fixed vector, on one set in $u$, its specialized norm is minimal among **all** vectors of the same germ size. This follows by comparing the finitely many possible leading coordinates.
3. Apply this comparison to basis products in a second space. Among the terms attaining the largest specialized size, the sum is a product of two leading sums. Orthogonality determines their germ sizes, and the [product comparison](SigmaPipePaper.lean#L912) prevents cancellation at the specialized maximum. This gives multiplicativity for all pairs on one set in $u$. Enlarge the spaces to include squares.
4. Normalize on $1$ and the initial pair. Every later coordinate has specialized norm at least one by comparison with $1$. The cubic equation bounds the product of the next norms by one, so [induction](SigmaPipePaper.lean#L1108) forces both to stay one. Evaluation can only decrease the norm on a common large set. At $p=3$, a [triangular linear independence argument](SigmaPipePaper.lean#L1486) also transfers the strict inequality $|Q_i+1|_3<1$.

## Recovering a shift

In the second ultrapower, the switched affine rule holds exactly, so the column rank over $K$ is at most $2r+1$. Choose linear representatives fixing $1$. They satisfy the rules everywhere. All cubic identities hold on one set in $u$ since their errors lie in a finite-dimensional space of products. Apply the uniform tests at all $k$ primes and at $3$.

On that set, start with a matching frame and advance by induction. The predicted pair $b,t$ at a new position is integral at every prime. It satisfies $bt^2=aq^2$ with the actual prime factors. Each earlier input, including $1$, is at most $aq^2/M^2$ by monotonicity and the size of the factors. Thus $|b|<aq^2$, so $t=\pm q$, and the residue at $3$ fixes the sign. This proves [simultaneous agreement](SigmaPipePaper.lean#L2296).

Infinitely many translates of each coordinate sequence now lie in a finite-dimensional space over $K$. A linear dependence of distinct translates gives a [recurrence](SigmaPipePaper.lean#L1585). The earlier [recurrence obstruction](README.md) rules this out, proving [SigmaPipe.no_echo](SigmaPipePaper.lean#L2325). Recurrent sampling supplies the required repetitions from arbitrary switching on a finite menu.

## Verification

First check [SigmaTonePaper.lean](README.md#verification) and [SigmaChordPaper.lean](SWITCHING.md#checking-the-proof). In the same environment run

```sh
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SigmaPipePaper.olean SigmaPipePaper.lean
leanchecker --verbose SigmaPipePaper
```

Lean 4.33.1 and 4.34.1 passed these checks on identical source, SHA-256 `cf769f6f4e171704a5cc9f5aeb3086600c73e250dd47463a3b403920fb651d72`. All five printed axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`.
