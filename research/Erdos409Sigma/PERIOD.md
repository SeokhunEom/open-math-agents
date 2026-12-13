# Counting periods in the cofactor problem

## Admissible words

Consider infinite words $c$ with [three requirements](SigmaPeriodAll.lean#L97).

* $2\le c_i\le B$.
* Each $c_i$ is coprime to each $\sigma(c_j)$, where $\sigma$ denotes the sum of divisors.
* For every prefix length and every $R$, that prefix is realizable by $x_i=c_iq_i$ with primes $q_i>R$ coprime to $c_i$, and $x_{i+1}+1=\sigma(x_i)$.

Different lengths can use different witnesses. These requirements follow from the [restrictions on extracted words](words/SigmaExtensionAll.lean#L1718) for the bounded, nonsquare, cube-free stretches in the R2.H2 problem.

## The center

A block of length $d>0$ beginning at $i$ gives an affine map

$$D x_{i+d}=A x_i+E,\qquad D=\prod_{j=i}^{i+d-1}c_j,\qquad A=\prod_{j=i}^{i+d-1}\sigma(c_j).$$

Write $\Delta=A-D>0$. The fixed point is $-E/\Delta$. Call the positive ratio $E/\Delta$ the center. We have $\gcd(A,D)=1$, $\gcd(E,D)=c_i$ and $E\le B^3\Delta$. The last estimate follows by composing the one-letter maps, whose translations before division are $c_j(\sigma(c_j)-1)\le B^3$.

If $d$ is a period, the [residue obstruction](words/SigmaExtensionAll.lean#L1627) gives $\operatorname{rad}(\Delta)\mid E$. The same [test](SigmaPeriodAll.lean#L507) holds if the block occurs at positions $i+jd$ for all $0\le j\le (B^2)^d$. In fact only primes dividing $\Delta$ matter. For each such prime $p$, the first $p$ consecutive copies suffice to obtain $p\mid E$.

## A shared prefix

Consider a second such block of length $m$ with quantities $D',A',E',\Delta'$. Assume both tests and a common prefix of length $n\le\min(d,m)$. With $D_n$ the product of the common letters, composition modulo $D_n$ gives

$$D_n\mid E\Delta'-E'\Delta.$$

The test also makes the product $\operatorname{rad}(\Delta)\operatorname{rad}(\Delta')$ divide both terms. It is coprime to $D_n$. Thus [unequal centers](SigmaPeriodAll.lean#L317) would imply

$$2^n\operatorname{rad}(\Delta)\operatorname{rad}(\Delta')\le B^3 A A'.$$

Let $t$ be fixed and $d+m\le tn$. For $r=(B^2)^t$, we have $AA'\le (2^n)^r$. All primes dividing $AD$ or $A'D'$ are at most $B^2$. [Apply abc](SigmaPeriodAll.lean#L191) to $D+\Delta=A$ and its primed version, with $S=(B^2)!$. We obtain

$$(A A')^r\le K_r^2\left(S^2\operatorname{rad}(\Delta)\operatorname{rad}(\Delta')\right)^{r+1}.$$

Combining the inequalities and cancelling $(AA')^{r+1}$ yields $2^n\le K_r^2(S^2B^3)^{r+1}$. This [forces equal centers](SigmaPeriodAll.lean#L350) for sufficiently large $n$, uniformly in both lengths and words.

## Recovery and counting

For blocks passing the test with the same products $A,D$, equal centers imply equal translations. [Reading off the first letter by gcd](SigmaPeriodAll.lean#L107) and removing it recursively recovers the entire block. This applies to [high powers](SigmaPeriodAll.lean#L518).

For periodic words, suppose instead that the two alphabets, meaning the sets of letters actually occurring, are equal. Then $c_i$ divides the other product $D'$. By equality of centers it divides $E'\Delta$ and is coprime to $\Delta$. Thus $c_i\mid\gcd(E',D')$, the other [initial letter](SigmaPeriodAll.lean#L453). Reversing the roles gives equality. The [rotation equation](SigmaPeriodAll.lean#L396) then gives equal centers at the next position. This recovers both infinite words in full.

Every period $d\le M$ can be replaced by a multiple between $n$ and $n+M$. Consequently for each fixed $t$, whenever $M\le tn$ and $n$ is sufficiently large, the alphabet and first $n$ letters give an [injective encoding](SigmaPeriodAll.lean#L654) with at most $2^{B+1}(B+1)^n$ codes. Taking $n=\lfloor M/(2(B+1)r)\rfloor$ gives the [subexponential bound](SigmaPeriodAll.lean#L694) for each positive integer $r$.

The result does not require the primes to repeat. It does not bound the number of nonperiodic words or the length of a single finite occurrence in an orbit. See the [reproduction instructions](README.md#reproduction).
