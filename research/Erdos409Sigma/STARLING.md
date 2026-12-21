# Balanced parts in a bounded cofactor word

Let $x_0>1$, $x_{i+1}=\sigma(x_i)-1$, and let every unitary divisor of every term be $0,1,4$ or $9$ modulo $12$. Assume for the moment that there is no squarefree term. This is the counterexample setting for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

## A necessary condition

Suppose $t_i=x_i/\mathrm{rad}(x_i)\le B$ for all $i\ge a$. Write $p(n)$ for the number of distinct words of length $n$ in $t_a,t_{a+1},\ldots$. Pick **any** shift $s\ge a$ with $x_s>B^4$. From this point set

$$
 c_i=t_{s+i}\mathrm{rad}(t_{s+i}),\qquad
 d_j=\mathrm{denominator}\left(\prod_{i<j}\frac{\sigma(c_i)}{c_i}\right)
$$

in lowest terms. [SigmaPlover.tail](SigmaPloverPaper.lean#L144) and the projection identity give $x_{s+i}=c_i P_i$ with $P_i>B^2$ prime, $1<c_i\le B^2$ square and $\gcd(c_i,P_i)=1$. Repeated prime factors of the square root of $c_i$ are allowed.

[**SigmaStarling.direct**](SigmaStarlingPaper.lean#L105) proves that if $p(n)/n$ fails to tend to infinity then both conclusions below hold.

1. For every positive integer $H$ there are arbitrarily large $m$ such that $d_j\le 2^m$ for **all** $j\le Hm$.
2. Fix a finite directed graph with positive integer edge labels $D_e$. There is a constant $K$ depending only on this labeled graph. For **every** walk with successive labels $c_0,c_1,\ldots$, every $r,H>0$ and arbitrarily large $m$, each prefix of length $j\le Hm$ admits the following decomposition. Discard at most $m/r$ edge occurrences. Partition the others into parts of size $1$ through $K$. Within each part the incoming and outgoing counts are equal at every vertex and
   $$
   \prod D_e\ \bigg|\ \prod \sigma(D_e)
   $$
   with multiplicities.

The parts may be disconnected and the indices in a part need not be consecutive. The partition may depend on the prefix. [Every edge of positive lower density](SigmaSkylarkPaper.lean#L165) occurs in at least one such part supported on edges of the walk. Even without a density assumption some nonempty part exists. A one-vertex graph retains the multiplicative constraint alone. States can also track consecutive letters or residues.

The two extra assumptions on the ratio word and the possibility of balanced parts remain obstacles to proving termination.

## Main ingredients

* [SigmaNuthatch.arbitrary](SigmaNuthatchPaper.lean#L404) weakens the finite-place convergence in the [sparse comparison](MAGPIE.md) to arbitrarily late small partial sums. In the differentiation step the original sums and the differentiated sums are compared at the same indices.
* [SigmaRedstart.uniform](SigmaRedstartPaper.lean#L318) uses reduced fractions separately at each cut of an integral affine path. No monotonicity of the denominators or coprimality across different cuts is assumed.
* [SigmaFantail.window](SigmaFantailPaper.lean#L344) applies this to finite paths satisfying $c_i x_{i+1}=\sigma(c_i)x_i+c_i(\sigma(c_i)-1)$. For fixed $B,K,J,L$ and any function $g$ there is $R>0$ with the following property. Suppose $1<c_i\le B$, $n\ge R$, $M\ge Rn$, the equations hold for $i<M$, $0<x_0\le 2^{Jn}$, and there are at most $Kn$ words of length $n$ starting at positions $0$ through $M$. Then some $L\le k\le R$ satisfies $g(k)\le R$ and $d_i\le 2^{kn}$ throughout $0\le i\le g(k)n$. Use $g(k)=Hk$ to get the first conclusion.
* [SigmaTurnstone.walk](SigmaTurnstonePaper.lean#L375) works for arbitrary positive edge weights $D_e,A_e$. A reduced denominator of $\prod (A_e/D_e)$ at most $2^m$ permits at most $K(m+1)$ exceptions to a decomposition as in the second conclusion, with $A_e$ in place of $\sigma(D_e)$. Write the prime valuations and flow conditions as a finite system of inequalities. Dickson's lemma bounds the minimal nonzero solutions after adjoining slack and error coordinates. Only parts carrying errors have to be discarded.

## Verification

The seven new files compiled and passed individual kernel replay with 108 axiom reports on Lean 4.34.1. [SigmaTurnstonePaper.lean](SigmaTurnstonePaper.lean) imports only Mathlib and also passed compilation and kernel replay on Lean 4.33.1 with all 36 reports matching.

For a full source rebuild of 916 OpenAI Math modules and 2,458 application modules, use the [pinned setup](README.md#reproduction) and run

~~~sh
python3 -u check_starling.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
