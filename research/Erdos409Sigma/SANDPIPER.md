# A trillion bound for the repeated part of an orbit

Write $x_0>1$, $x_{i+1}=\sigma(x_i)-1$ and $t_i=x_i/\mathrm{rad}(x_i)$. Assume every unitary divisor of each $x_i$ lies in $0,1,4,9\bmod12$, as in [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). For a tail of the sequence $t$, let $p(n)$ count its distinct consecutive blocks of length $n$.

[**SigmaSandpiper.trillion**](SigmaSandpiperDirect.lean#L27) proves that a squarefree term is reached if the following two conditions hold on a tail.

* $t_i\le 10^{12}$.
* $p(n)/n$ fails to tend to infinity.

Both hypotheses are used. This raises the [previous threshold](CURLEW.md) and gives a new restriction even for a larger bound on $t_i$.

## One large prime power

Call $x$ a hit when some prime $p\ge5$ and integer $e\ge4$ satisfy
$$
 p^e\mid x,\qquad p^{e-1}>10^{12}.
$$

Assume that $t_i\le B$ on a tail with the same complexity condition, and that no term is squarefree. [**SigmaSandpiper.necessary**](SigmaSandpiperDirect.lean#L16) gives arbitrarily late hits. In fact, take any $s$ on that tail with $x_s>B^4$ and any $K$ with $B^2\le2^K$. There is an explicit $H$ depending only on $K$. For every integer $L>0$ there are arbitrarily large $m$ such that, **simultaneously for all** $m\le j\le Lm$, more than $j$ of $x_s,\dots,x_{s+Hj-1}$ are hits.

There is also a [standalone arithmetic theorem](SigmaSandpiperBalanced.lean#L14). Take any nonempty finite family of odd squares $c_i>1$ with $3\nmid\sigma(c_i)$ for all $i$. If
$$
 \prod_i c_i \ \bigm|\ \prod_i\sigma(c_i),
$$
then one of the $c_i$ is a hit. The exponent can be taken to be the exact exponent of $p$ in $c_i$, hence even. This includes the case of one odd square dividing its divisor sum.

## Choosing weights

For a nonnegative integer weight $w$ on primes define $\lambda(n)=\sum_q v_q(n)w(q)$. The [key inequality](SigmaSandpiperAll.lean#L50) is
$$
 \lambda(\sigma(c))<\lambda(c)
$$
for each odd square $c>1$ prime to three with $3\nmid\sigma(c)$ that is not a hit. It suffices to prove this for each exact prime power $p^e$ in $c$. In the standalone theorem divisibility of the products itself shows that all $c_i$ are prime to three. Summing the inequalities would contradict monotonicity of $\lambda$ under divisibility.

The [generator](sandpiper.py) uses these rules.

1. For even $e\ge4$, the restriction $p^{e-1}\le10^{12}$ gives $p\le10000$. Factor the eligible sums $\sigma(p^e)$, skipping cases where $p\equiv1\bmod3$ and $3\mid e+1$.
2. Take as keys all input primes and every output prime congruent to two modulo three. For each key in this last residue class add the row for its square. Prime factors of $\sigma(p^2)$ are one modulo three whenever $3\nmid\sigma(p^2)$.
3. Begin with weight one at each key. Raise the weight at $p$ whenever necessary to satisfy $e w(p)>\lambda(\sigma(p^e))$. The resulting 2,062 key weights are between one and eight.
4. Off the table, give weight zero to primes one modulo three and $q^3$ to all other primes $q$. On the table cap the weight at $q$ for primes one modulo three. For a missing square row with $3\nmid\sigma(p^2)$, we obtain $\lambda(\sigma(p^2))\le\sigma(p^2)<2p^3$. This [covers the infinite range](SigmaSandpiperCheckAll.lean#L269).

The certificate checks 6,514 primality proofs and 2,749 factorizations. Lean checks the [Lucas tests](SigmaSandpiperCheckAll.lean#L56), [row inequalities](SigmaSandpiperCheckAll.lean#L186) and [coverage](SigmaSandpiperCheckAll.lean#L330), including the gaps between keys. SymPy supplies witnesses. The numerical decisions use kernel reduction.

## From products to prefixes

Use the letters $c_i=t_{s+i}\mathrm{rad}(t_{s+i})$ from [Starling](STARLING.md). Write $J=\sum_{0\le p\le 2^{2K}}w(p)$, using the same table function on every integer. Truncate the weights at $J$, which leaves the scores of the letters and their divisor sums unchanged. If the reduced denominator of $\prod_{i<n}\sigma(c_i)/c_i$ is at most $2^m$, its truncated score is at most $mJ$. Writing $f$ for the number of failed strict drops among the first $n$ letters gives [the bound](SigmaSandpiperAll.lean#L159)
$$
 n\le mJ+(2KJ+1)f.
$$
The tests from [Curlew](CURLEW.md) allow at most $m+1$ failures besides hits. Thus $H=J+3(2KJ+1)+1$ works by [the counting lemma](SigmaSandpiperAll.lean#L225) and [the simultaneous denominator bounds](SigmaSandpiperOrbit.lean#L19).

## Reproduction

Use Python with SymPy 1.14.0 and the [pinned Lean setup](README.md#reproduction).

~~~sh
python3 check-sandpiper.py --lean /path/to/lean/bin/lean --mathlib /path/to/mathlib4
python3 check-sandpiper.py --lean /path/to/lean-4.34.1/bin/lean \
  --mathlib /path/to/mathlib4 --deps /path/to/objects
python3 -u check_sandpiper.py --lean /path/to/lean-4.34.1/bin/lean \
  --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The first command rebuilds the arithmetic results in an empty directory. The [Lean 4.33.1 run](checks/sandpiper-4.33.1.log) checked 37 modules and 208 axiom reports. The second adds the orbit results using dependencies through SigmaStarlingPaper. The [Lean 4.34.1 run](checks/sandpiper-4.34.1.log) rebuilt and replayed 41 modules with 228 reports. Both regenerate 32 certificate modules and compare their source hashes.

The third command is for a full rebuild. Its source check with `--sources-only` covered 916 OpenAI Math modules and 2,499 application modules. See [Dunlin](DUNLIN.md) for the independent replay of the common dependencies.
