# Finite words forced by the unitary-divisor hypothesis

[**SigmaExtension.direct**](SigmaExtensionAll.lean#L1784) applies to step R2.H2 of the [σ(n) − 1 problem](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). This is a necessary condition for failure of termination. It does not decide R2.H2.

Let $x$ be the forward orbit of $n>1$. Assume that every unitary divisor of every iterate is a square residue modulo 12 and that no iterate is squarefree. Fix any bound $B$. Call an index good if the iterate is a nonsquare, is cubefree and has

$$c=(x/\operatorname{rad}x)^2 \le B.$$

Then $x=cp$ with $p$ prime and coprime to $c$, and $c>1$. Either every interval of some fixed positive length contains a bad index, or we obtain a [uniformly recurrent word](SigmaExtensionAll.lean#L1308) of labels $c_i$. Every prefix occurs in arbitrarily late good stretches. Uniform recurrence refers to the extracted word and means that each finite factor reappears with bounded gaps. The argument does not assert uniform recurrence along the original orbit.

## Arithmetic tests on finite factors

The [restrictions](SigmaExtensionAll.lean#L1718) apply to every such uniformly recurrent word. Compose the one-step equations $c_i x_{i+1}=\sigma(c_i)x_i+c_i(\sigma(c_i)-1)$ to obtain the affine relation

$$D x_{i+d}=A x_i+E,\quad D=\prod_{j=i}^{i+d-1}c_j,\quad A=\prod_{j=i}^{i+d-1}\sigma(c_j).$$

Start with $(D,A,E)=(1,1,0)$. Appending the letter $c$ sends this to $(Dc,A\sigma(c),\sigma(c)E+Dc(\sigma(c)-1))$. For $d>0$,

- $\gcd(E,Dc_{i+d})=c_i$ and $\gcd(E,A)=1$. In particular $\sigma(c_i)-1$ is coprime to $c_{i+1}$. After $q^2$ with $q$ prime, the next label is prime to $q$.
- If a prime $r$ divides $A-D$ and does not divide $E$, then the factor [cannot occur $r$ consecutive times](SigmaExtensionAll.lean#L1616). In a sufficiently late copy, the $r$ starting states multiplied by $D$ are nonzero modulo $r$. They form an arithmetic progression with nonzero step $E$, which must include zero.
- For every [period](SigmaExtensionAll.lean#L1627), every cyclic rotation therefore has $\operatorname{rad}(A-D)\mid E$.

## Extension graphs and periodicity

For a factor $w$, record the pairs of letters $(a,b)$ for which $awb$ occurs. Use a separate vertex set on each side for the letters seen there. [ConnectedAt](SigmaExtensionAll.lean#L17) expresses connectivity by requiring a truth value on occurrences that depends only on the left letter and only on the right letter to be constant. See [Goulet-Ouellet on extension graphs](https://arxiv.org/pdf/2106.00452#page=2) for terminology. Our length zero condition includes the empty word.

If all extension graphs from some length $l$ onwards are connected, then [each length $l$ factor has a unique follower](SigmaExtensionAll.lean#L703) and the word is [periodic from the start](SigmaExtensionAll.lean#L721). Thus a nonperiodic word as above has disconnected extension graphs at unbounded lengths. Even a single label $q^2$ with $q$ prime forces at least one disconnected extension graph, possibly at length zero.

For each large prime the affine maps admit a path avoiding zero. Over a uniformly recurrent word, the sets of states realized at occurrences of sufficiently long factors all have minimum size. Connected extension graphs let equality of these sets descend to length $l$. The sets have nonzero cardinality in the prime field since they avoid zero. Their [arithmetic means](SigmaExtensionAll.lean#L401) follow the same affine maps. Two identical factors give the same means at their ends. Composing along two return blocks and eliminating that mean gives an integer determinant identity, since it holds at every sufficiently large prime. The congruence condition modulo 3 and the squarefree bases of the labels imply that all labels are coprime to all label sums of divisors. This lets the determinant identity force mutual divisibility of the two following letters.

## Independent checks

The file imports only Mathlib. Use a built checkout of [Mathlib for Lean 4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) or [Mathlib for Lean 4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Pass the Lean executable in the matching toolchain.

```sh
python3 check.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/mathlib4
```

If Mathlib is a Lake package, add `--packages /path/to/project/.lake/packages`. The script compiles into a fresh temporary directory with warnings as errors, compares [70 axiom reports](axioms.txt) and runs leanchecker. The logs for [4.33.1](check-4.33.1.log) and [4.34.1](check-4.34.1.log) record the exact source digest and toolchain commits. The normal form and growth lemmas are from [the author's earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/262203).
