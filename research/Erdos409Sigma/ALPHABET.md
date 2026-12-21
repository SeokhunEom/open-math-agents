# Restrictions on two or three repeated cofactors

Let $x_0>1$, $x_{i+1}=\sigma(x_i)-1$ and suppose every unitary divisor of every term is $0,1,4$ or $9$ modulo $12$. Assume that no term is squarefree. This is the counterexample setting for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

Suppose $t_i=x_i/\mathrm{rad}(x_i)\le B$ for $i\ge a$. Choose any $s\ge a$ with $x_s>B^4$. Write $X_i=x_{s+i}$ and $c_i=t_{s+i}\mathrm{rad}(t_{s+i})$. Then $X_i=c_iP_i$ with $1<c_i\le B^2$, $c_i$ square and $P_i>B^2$ prime. Call the distinct values of $c_i$ letters. Write $P(n)$ for the number of distinct length-$n$ blocks in the ratio sequence starting at $a$.

## Results

* Without any restriction on $P(n)$, two prime powers cannot cover the letters. A prime power cannot occur twice in succession. With two values this would force alternation, excluded by [separation of suffixes](PUFFIN.md). See [SigmaAlphabetRuns.no_two_powers](SigmaAlphabetRunsPaper.lean#L266).
* Still without a complexity restriction, if there are at most three letters, some letter $Z$ satisfies $\gcd(Z,\sigma(Y))=1$ for **every other** letter $Y$. This is [SigmaAlphabetRules.source](SigmaAlphabetRulesPaper.lean#L282).
* If $P(n)/n$ does not tend to infinity, [SigmaAlphabet.direct](SigmaAlphabetPaper.lean#L37) requires **at least three** letters. If all are prime powers it requires **at least four**.

These conditions also hold when the start $s$ is moved arbitrarily far out.

## The remaining three-letter case

Keep the complexity hypothesis and suppose there are at most three letters, none of which divides its own divisor sum. Write $V(n)$ for the reduced denominator of $\prod_{i<n}\sigma(c_i)/c_i$. The [three-letter theorem](SigmaAlphabetRunsPaper.lean#L249) gives three distinct letters $A,B',Z$ with these properties.

1. Some constant $C$ bounds the number of occurrences of $Z$ among the first $n$ letters by $Cm$ whenever $V(n)\le2^m$. Neither $A$ nor $B'$ has such a bound.
2. $A$ and $B'$ are coprime and every prime dividing one divides the divisor sum of the other. They cannot be adjacent in either order.
3. Each of $A$ and $B'$ occurs in arbitrarily long constant stretches. For $Y$ equal to either of them and every prime $p\mid Y$, $\sigma(Y)$ is neither zero nor one modulo $p$. Every prime dividing $\sigma(Y)-Y$ divides $Y-1$.

The third property uses [the translation test](SigmaAlphabetRunsPaper.lean#L187) on long constant stretches. The three-letter alternative remains open, as does termination.

## How the restrictions arise

An edge $U\to V$ in the actual word forces $\gcd(\sigma(U),V)=1$ because $\sigma(U)\mid X_{i+1}+1$. If every letter among three received a prime from another letter's divisor sum, the changes of letter would follow a fixed directed cycle. On a change $U\to V$, let $W$ be the next different letter. There is a prime $p\mid\gcd(\sigma(U),W)$. The new term is $-1$ modulo $p$. While reading $V$, the residue evolves by the same affine rule at each step, since $p\nmid V$. Whether the next term is zero modulo $p$ determines whether the letter changes to $W$. Thus a repeated change of the same kind would force identical infinite suffixes, a contradiction.

For the complexity-dependent conclusions use the [small prefix bounds](STARLING.md). For every $H$ there are arbitrarily large $m$ with $V(n)\le2^m$ simultaneously for $n\le Hm$. Call letters with the bound in property 1 sparse. If a nonsparse letter contributes a positive amount to the signed denominator exponent at a prime, [another nonsparse letter](SigmaAlphabetCostsPaper.lean#L294) must make a negative contribution there. The [uniform large denominator theorem](PUFFIN.md) excludes an alphabet in which every letter with nonintegral slope is sparse. This gives two nonsparse letters and a forbidden direct change between them, requiring a third letter.

With three nonintegral slopes the letter receiving no external prime must be sparse. Both remaining letters must supply one another. Since neither can immediately follow the other, their [long runs](SigmaAlphabetCostsPaper.lean#L574) follow from counting the exits through the sparse letter.

## Verification

The [Mathlib checker](check_threeletters.py) uses the small prefix bounds as a hypothesis where needed. It compiles ten modules in an empty build directory, checks the source hashes and all 313 axiom reports, and replays the proofs in the kernel. This passed on Lean 4.33.1 and 4.34.1 with identical sources.

~~~sh
python3 -u check_threeletters.py --lean /path/to/toolchain/bin/lean \
  --mathlib /path/to/mathlib4
~~~

Use `--packages` for a separate Lake packages directory.

The connection to factor complexity in SigmaAlphabet uses OpenAI Math. Its three axiom reports passed compilation and individual kernel replay on Lean 4.34.1. A full source rebuild uses the [pinned setup](README.md#reproduction) and covers 916 OpenAI Math modules and 2,468 application modules.

~~~sh
python3 -u check_alphabet.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
