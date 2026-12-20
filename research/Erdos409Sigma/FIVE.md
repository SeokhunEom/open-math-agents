# One equation for all five-tuples of signed differences on a window

Consider the [prime chains of Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). The rows $0\le i\le L$ have primes $q_i,a_i>N$ with $q_i\equiv2\bmod3$, $a_i\equiv1\bmod12$ and
$$
X_i=a_iq_i^2\le N^5,\qquad X_{i+1}+1=(a_i+1)(q_i^2+q_i+1)\quad (i<L).
$$

[**SigmaKey.five_differences**](SigmaKeyPaper.lean#L893) gives the following result. Fix positive integers $k,m$. There exist $L>m$, $D$ and $T$ such that at every scale $N\ge T$ a list $\mathcal P_N$ of nonzero rational polynomials in five variables satisfies

$$
|\mathcal P_N|^k\le N,\qquad \deg P\le D \quad(P\in\mathcal P_N).
$$

Every length-$L$ chain has an interval $[i,i+m]$ and one $P\in\mathcal P_N$ with
$$
P(z_1,\ldots,z_5)=0\qquad\text{for all }(z_1,\ldots,z_5)\in (A-A)^5,
\quad A=\{0\}\cup\{a_t,q_t,X_t:i\le t\le i+m\}.
$$

The interval and the polynomial can depend on the chain. The list is common to all chains. Coordinates may repeat. There are no exceptional chains. Compared with the [six-coordinate theorem](RANK.md), the dimension drops by one at the cost of passing to a window and allowing the polynomial to come from a short list. The result still leaves open the required bound on the number of actual two-coordinate differences.

## Why five

Use a rational ultrapower and the [field $C$ of table constants](TABLES.md). Its elements have logarithmic height $O(\log N)$ and can be read on lists of size at most $N^{1/j}$ for each fixed positive $j$, along the ultrafilter. Consider a recurrent sample of arbitrarily long chains and all the observed bases, cofactors and the constant $1$.

* [Any six observations are dependent over $\mathbb Q$](SigmaKeyPaper.lean#L261), by the previous six-coordinate result.
* If five observations were algebraically independent over $C$, they would remain independent over $\mathbb Q$ and generate all the observations algebraically over $\mathbb Q$. In the rational ultrapower the only elements [algebraic over $\mathbb Q$](SigmaKeyPaper.lean#L25) are the rational constants. Algebraic disjointness then [preserves linear independence](SigmaKeyPaper.lean#L56) of every finite family of observations on extension of scalars from $\mathbb Q$ to $C$.
* By the [finite span bound](SigmaKeyPaper.lean#L150), all the observations would belong to one finite-dimensional $C$-space. This uses their size bound $N^5$ and the finite set of algebraic generators. It would force finite linear dimension over $\mathbb Q$, contradicting the [linear recurrence obstruction for recurrent samples](../Erdos409Tone/SigmaChordPaper.lean#L2254).
* Thus [every five](SigmaKeyPaper.lean#L313) are algebraically dependent over $C$. This extends to [all observations in the relative algebraic closure](SigmaKeyPaper.lean#L363), including the signed differences in the statement.

## Uniformity in the chain

For a fixed window there are finitely many ordered five-tuples. [Multiply their equations](SigmaKeyPaper.lean#L485), then specialize the coefficients and use the table bounds. This works along a given recurrent ultrafilter. To obtain a common list, assume the conclusion fails. Keep positions far from the end of a chain on which every window misses a prescribed family of lists. [Finite unions](SigmaKeyPaper.lean#L544) preserve the relaxed budget with exponent $k+1$. Consequently the conditions define a [forward-stable filter](SigmaKeyPaper.lean#L733). Passing to a [recurrent ultrafilter](SigmaKeyPaper.lean#L782) gives a list whose success at the current position contradicts avoidance.

## Verification

Use the [pinned Lean 4.34.1, Mathlib and OpenAI Math checkouts](README.md#reproduction). From this directory run

~~~sh
python3 -u check_five.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 \
  --target SigmaKeyPaper --jobs 4
~~~

The [checker](check_five.py) selects 1,503 application modules and the 916 external modules. It reads two additional sources from the sibling directory [Erdos409Tone](../Erdos409Tone). Source digests and expected axiom reports for the three additions are in [five.json](five.json). The SHA-256 of the new proof is `59b43bb5c5b85c62c56f27cda52188ff184eb3c7c0d3a4aa42cc85150f5ba995`.
