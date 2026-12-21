# The exact exponent of a large prime power

Write $\sigma$ for the sum of divisors. Suppose a nonempty finite family of odd squares $c_i>1$ satisfies $3\nmid\sigma(c_i)$ for every $i$ and
$$
 \prod c_i\ \bigm|\ \prod\sigma(c_i).
$$
[**SigmaIbis.balanced**](SigmaIbisBalanced.lean#L15) proves that there is some $i$ and a prime $p\ge5$ such that the **exact** exponent $e=v_p(c_i)$ satisfies
$$
 e\ge4,\qquad e\equiv0\ \text{or}\ 4\pmod 6,\qquad p^{e-1}>10^{12}.
$$
In particular, arbitrarily high powers with exponent $2\bmod6$ cannot supply this witness. The [one-square case](SigmaIbisBalanced.lean#L36) follows by taking a singleton. Both results use only Mathlib and the finite certificates below.

## Orbit consequence

Let $x_0>1$ and $x_{i+1}=\sigma(x_i)-1$. Assume every unitary divisor of every term is $0,1,4$ or $9\bmod12$ as in [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). On a tail suppose that $t_i=x_i/\operatorname{rad}(x_i)$ is bounded by $B$ and that the number of distinct length-$n$ blocks of the tail of $t$, divided by $n$, does not tend to infinity.

If there is no squarefree term, [**SigmaIbis.necessary**](SigmaIbisDirect.lean#L17) gives arbitrarily late $x_i$ with the same prime and exact exponent conditions as above. In fact, take any starting position $s$ on that tail with $x_s>B^4$ and any $K$ with $B^2\le2^K$. There is an explicit $H$ depending on $K$ and the fixed weights. For every $L>0$ there are arbitrarily large $m$ such that for every $m\le j\le Lm$ more than $j$ terms among $x_s,\ldots,x_{s+Hj-1}$ have such a witness. See [the window estimate](SigmaIbisAll.lean#L121) and [its application](SigmaIbisOrbit.lean#L20).

Equivalently, forbidding those exact exponents on a tail with these two properties [suffices to obtain a squarefree term](SigmaIbisDirect.lean#L28). This improves [Sandpiper](SANDPIPER.md) by tracking the actual valuation through the [coprime product](SigmaIbisAll.lean#L28). Unbounded ratios and the general block complexity problem remain open.

## An unbounded range of exponents

As in Sandpiper put $\lambda(n)=\sum_q v_q(n) w(q)$ with nonnegative integer weights. We certify
$$
 \lambda(\sigma(p^e))< e w(p)
$$
for every prime $p\ge5$ and even $e\ge2$ with $3\nmid\sigma(p^e)$ if **either** $p^{e-1}\le10^{12}$ **or** $3\mid e+1$. Multiplicativity of $\sigma$ gives [strict decrease on a square](SigmaIbisAll.lean#L60) with no exceptional valuation and coprime to six. In a balanced family the divisibility assumption excludes $3$ in every input and precludes a strict decrease of the total score.

The [generator](ibis.py) uses 2062 keys. It starts at $\lceil\log_2 p^{24}\rceil$ on the 1451 keys $p\equiv2\bmod3$ and one on the other 611 keys. It increases weights as needed at the 2749 finite factorizations. Outside the table the weight is zero at $1\bmod3$ and $\lfloor\log_2 p^{29}\rfloor$ elsewhere. The [checked bounds](SigmaIbisTable.lean#L103) give $2^{w(q)}\le q^{29}$ everywhere and $2^{w(q)}\le q^{25}$ at $q\equiv1\bmod3$.

For $e+1=3n$, only $p\equiv2\bmod3$ is possible. Write
$$
 Y=\sigma(p^{n-1}),\qquad Z=p^{2n}+p^n+1,\qquad \sigma(p^e)=YZ .
$$
Every prime factor of $Z$ is $1\bmod3$. Also $\sigma(p^j)^6\le p^{6j+1}$ for $p\ge5$. At a prime outside the keys, the [direct estimate](SigmaIbisTable.lean#L72) is
$$
 2^{6\lambda(YZ)}\le(YZ)^{150}Y^{24}\le p^{474n-145}<p^{168(3n-1)}\le2^{6e w(p)} .
$$

At a prime inside the keys, let $S$ be the 611 scored primes $1\bmod3$. For each $q\in S$ bound $v_q(p^{q-1}-1)$ over the 1451 input keys by $k_q$. Form $M=\prod_{q\in S}q^{k_q}$, a 9636-bit integer. For $q\mid Z$ in $S$ the [valuation estimate](SigmaIbisFinite.lean#L117) gives
$$
 v_q(Z)\le k_q+v_q(n).
$$
Thus $G=\gcd(Z,Mn)$ retains the entire score of $Z$. Except for $n=1$ and $p=5$ with $n=3,5$, already covered by the finite rows, [the scan](SigmaIbisFinite.lean#L216) proves $G^3\le(p^n)^5$. We check 256545 individual cases. At the first tested cutoff with $(Mn)^3\le p^{5n}$, [induction](SigmaIbisFinite.lean#L230) supplies every subsequent exponent. This gives the [key estimate](SigmaIbisTable.lean#L58)
$$
 2^{6\lambda(YZ)}\le Y^{174}G^{150}\le p^{424n-145}<p^{144(3n-1)}\le2^{6e w(p)} .
$$

## Reproduction

Use Python with SymPy 1.14.0 and the [pinned setup](README.md#reproduction). The scripts regenerate the Sandpiper primality witnesses and the 51 new modules. All modular tests, scans, cutoffs and score comparisons in the proof are checked by the Lean kernel.

~~~sh
python3 check-ibis.py --lean /path/to/lean/bin/lean --mathlib /path/to/mathlib4
python3 check-ibis.py --lean /path/to/lean-4.34.1/bin/lean \
  --mathlib /path/to/mathlib4 --deps /path/to/objects
python3 -u check_ibis.py --lean /path/to/lean-4.34.1/bin/lean \
  --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The first command rebuilds the arithmetic results in an empty directory. The second adds the orbit results using cached dependencies through SigmaStarlingPaper. The third is a full rebuild. Its source check with `--sources-only` covered 916 OpenAI Math modules and 2538 application modules, with 122 axiom reports on the 57 Ibis modules.

The [Lean 4.33.1 run](checks/ibis-4.33.1.log) passed for all 76 arithmetic modules and 306 axiom reports. The [Lean 4.34.1 run](checks/ibis-4.34.1.log) also checked the orbit application, for a total of 80 modules and 326 reports. Each selected module passed kernel replay.
