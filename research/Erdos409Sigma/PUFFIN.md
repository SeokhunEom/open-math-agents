# Returns and reduced denominators in the sigma iteration

Let $x_0>1$ and $x_{i+1}=\sigma(x_i)-1$. Suppose every unitary divisor of every term is $0,1,4$ or $9$ modulo $12$. Assume that no term is squarefree. This is the counterexample hypothesis for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

Start at any position $a$ and write $X_i=x_{a+i}$, $t_i=X_i/\mathrm{rad}(X_i)$, $c_i=t_i\mathrm{rad}(t_i)$. The letter $c_i$ is the product of the prime powers in $X_i$ with exponent at least two. For $i,d\ge0$ write

$$
 \prod_{j=i}^{i+d-1}\frac{\sigma(c_j)}{c_j}=\frac{U(i,d)}{V(i,d)}
$$

in lowest terms. [SigmaPuffin.direct](SigmaPuffinPaper.lean#L330) gives the following restrictions on every such tail.

## Bounded ratios

If the $t_i$ are bounded then some finite prefix of the ratio word occurs only at position zero. Moreover,

$$
 \forall K\ \exists A,L\ \forall i\ge A\ \exists d\le L,\quad V(i,d)>K.
$$

The length bound is independent of the starting position. The same $L$ works from **every** position in **every** limit of shifts tending to infinity, by [SigmaPuffin.on_limits](SigmaPuffinPaper.lean#L298). These conclusions require no bound on the number of distinct factors of a given length.

To see the uniformity, suppose $t_i\le B$ and start late enough that $X_0>B^4$. The [bounded tail lemma](SigmaPloverPaper.lean#L144) gives $X_i=c_iP_i$ with $P_i>B^2$ prime, $c_i\le B^2$ and $\gcd(P_i,c_i)=1$. Thus $c_i=\gcd(X_i,M)$ for $M=(B^2)!$. On a match of length $d$ starting at $i$ and $j$, the affine equations give

$$
 V(i,d)(X_{j+d}-X_{i+d})=U(i,d)(X_j-X_i).
$$

Fix a positive $D$. Equal residues of $X_i$ and $X_j$ modulo $DM$ determine identical letters up to the first $d$ for which $V(i,d)\nmid D$. They also determine that first failure. A residue whose denominators always divide $D$ can occur at most once, since equal infinite suffixes would give a recurrent bounded tail. Hence there are [at most $DM$ exceptional positions](SigmaPuffinPaper.lean#L233). There are only finitely many first failures on the remaining residue classes. Take $D=K!$.

## Recurrent cofactor words

Suppose instead that every prefix of the $c_i$ occurs again. Then [every term](SigmaOuzelPaper.lean#L180) is $X_i=c_iP_i$ for a prime $P_i$ coprime to $c_i$. For any finite set $S$ of the observed $P_i$, any $k$ and any prefix length $\ell$, there are arbitrarily large $d$ with

$$
 c_{d+j}=c_j\quad (0\le j<\ell),\qquad
 \left(\prod_{p\in S}p\right)^k\mid U(0,d).
$$

For a fixed $i$, no later occurrence of $c_i$ has $X_j\equiv X_i\bmod P_i$. Among longer and longer blocks starting at $i$, choose one minimizing the number of residues of $X_j$ modulo $P_i$ at its occurrences $j\ge i$. At any positive return distance $d$ of this block, $P_i$ must divide $U(i,d)$. Otherwise the displayed difference identity recovers the initial residue from the terminal one. Extending the block by $d$ would then strictly decrease the number of residues, since the terminal occurrence misses the original residue. This is [SigmaOuzel.Walk.required](SigmaOuzelPaper.lean#L332).

Rotating products inside a matching prefix gives simultaneous divisibility for any finite set. Copying an earlier return and its following prefix gives a longer return whose reduced slope is the product of the two slopes. The selected primes cannot cancel in this product. Induction gives [all powers](SigmaAukPaper.lean#L178).

In particular each $P_i$ divides a later $\sigma(c_j)$. The $P_i$ observed at returns to a single letter grow without bound, so the ratios are [unbounded on every suffix](SigmaOuzelPaper.lean#L517). This proves the isolation used in the first argument. The existence of a squarefree term remains open.

## Verification

The [standalone checker](check_puffin.py) uses Mathlib alone. It checks the source hashes, compiles the five modules in an empty build directory with warnings treated as errors, compares all 162 axiom reports and runs kernel replay. It passed on Lean 4.33.1 and Lean 4.34.1 with identical source files.

~~~sh
python3 -u check_puffin.py --lean /path/to/toolchain/bin/lean \
  --mathlib /path/to/mathlib4
~~~

Use `--packages` for a Lake packages directory outside the Mathlib checkout.
