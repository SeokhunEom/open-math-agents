# Short lists when the cofactor is smaller than the square by a fixed power

Consider the signed difference problem in [Erdős 409, R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). At each site $0\le i\le L$ there are two distinct primes $a_i,q_i>N$ with $a_i\equiv1\bmod 12$, $q_i\equiv2\bmod 3$, and $X_i=a_iq_i^2\le N^5$. For $i<L$ require
$$
 X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
Call a list short when it has at most $N^{d/(d+1)}$ entries for a fixed positive integer $d$. It may depend on $N$ and must work simultaneously for all chains under consideration.

## Hitting theorem

Fix integers $k>0$ and $h\ge0$. Use these two tests on input sites $0\le i<L$.
$$
 B_i\quad N a_i^k\le q_i^{2k}, \qquad G_i\quad a_i^{2k}\le N^{4k+1}.
$$
Assume $B_i$ holds throughout and every $h+1$ consecutive inputs have a site satisfying $G_i$. For a sufficiently long fixed length $L$ and every sufficiently large $N$ there are short lists hitting

* [a state](SigmaCrestPaper.lean#L380) $X_i$ before the last site,
* [a signed pair](SigmaCrestPaper.lean#L386) $(q_{i+1}-q_i,a_{i+1}-a_i)$ at an actual transition.

With one additional transition, a [third list](SigmaCrestPaper.lean#L392) hits a triple of consecutive minima $\min(q_i,a_i)$. In particular, when $B_i$ holds throughout, [the state bound](SigmaCrestPaper.lean#L593) $X_i^k\le N^{4k+2}$ at every input suffices. Indeed this forces $G_i$.

## What remains

[**SigmaCrest.reduction**](SigmaCrestPaper.lean#L471) proves that for every fixed $k>0$ and $0\le\alpha<\beta$ the unrestricted signed difference problem is equivalent to the following two requirements. Each allows its own length and exponent.

1. Obtain a short list when $B_i$ holds and $G_i$ fails at every input. [Every such input](SigmaCrestPaper.lean#L575) for $N>1$ satisfies
$$
 k>2,\qquad N^2<a_i<q_i^2,\qquad X_i^k>N^{4k+2},\qquad
 N^{4k+3}<q_i^{4k}<N^{6k-1}.
$$
2. For each fixed $h>0$ obtain a short list if $(a_i a_{i+1})^\beta>N^{2(\beta+\alpha)}$ at every edge and every $h$ consecutive inputs contain a failure of $B_i$.

For $k=2$ [only the second requirement remains](SigmaCrestPaper.lean#L581). These results leave the general signed difference problem and termination open. They can be used independently of the earlier tests in [Juniper](JUNIPER.md).

## How the power saving enters

* In a quartic integral path with common nonzero leading coefficient $F$ and $16|F|\le N^2$, write $c_i$ for the slope of the linear base and $b_i$ for the quadratic coefficient of the cofactor. At a prime sample the double root gives $|b_i|q_i^2\le 16\max(a_i,q_i)|c_i|^2$. Under $B_i$ we have $N|b_i|^k\le(16|c_i|^2)^k$. Apply [Kittiwake](KITTIWAKE.md) with parameter $4k$ and use $F=b_ic_i^2$. On $14400k+2$ sites [one obtains](SigmaShearwaterPaper.lean#L120) $N^4\le(16C)^{4k}|F|$, impossible for large $N$.
* On a rational quartic family a large set $S$ of samples would give an arithmetic progression with integral coefficients and the above bound on $F$ by the lattice volume estimate. Hence [the uniform bound](SigmaShearwaterPaper.lean#L307) $|S|^{12}\le N^{11}$. For a quintic rigid path at least one of the first two cofactors is cubic. The inequality $a_i^2\le X_i\le N^5$ suffices to apply the small-value estimate to that cubic. This gives [the same bound for either degree](SigmaKelpPaper.lean#L89).
* [Apply the rigid path theorem](SigmaKelpPaper.lean#L164) to a list of at most $N^{1/288}$ nonzero bivariate equations of fixed bounded bidegree. If the first three rows each satisfy a listed equation and $B_i$ holds on $14400k+4$ rows, one of the three pairs is in $J\cup E$ with $|J|^{48}\le N^{47}$ and $|E|^{24}\le N^{23}$. Both lists are uniform.
* To remove the equations, [the rank argument](SigmaCrestPaper.lean#L271) uses a recurring block of $14400k+4$ inputs with $B_i$ and a recurring site $i$ satisfying $NX_i^D\le(Nq_i q_j q_t)^D$ for every two later inputs $j,t$, possibly equal. The two gap bounds are independent. In the hitting theorem use $D=4k$. At a site with $G_i$, multiply $X_i^{2k}\le N^{4k+1}q_i^{4k}$ by the inequalities $NX_i^k\le q_j^{4k}$ and $NX_i^k\le q_t^{4k}$ from $B_j,B_t$ and monotonicity.
* Finally apply the interval decomposition twice as in [Alder](ALDER.md), starting with the large-product reduction from [Oak](OAK.md).

## Verification

The three new files passed Lean 4.34.1 compilation and individual kernel checks with 62 axiom reports. For the full dependency check use the [pinned setup](README.md#reproduction), keep the sibling directory Erdos409Tone and run

~~~sh
python3 -u check_crest.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~

This checks 916 OpenAI Math modules and 1,536 application modules. The quartic sparsity theorem alone has a [separate checker](check_shearwater.py) for 26 modules with Mathlib alone.

~~~sh
python3 -u check_shearwater.py --lean /path/to/toolchain/bin/lean \
  --mathlib /path/to/mathlib4
~~~

On Lean 4.33.1 and 4.34.1 the separate build and kernel replay both passed for all 26 modules with 1,106 matching axiom reports. This second checker also reproduces [Kittiwake](KITTIWAKE.md). On Lean 4.33.1 it explicitly rewrites one tactic in the earlier proof of SigmaIvy.light in the temporary directory, verifies the source hash before and after that change, and compares the same axiom reports. On 4.34.1 it uses the original source throughout. If dependencies are installed alongside Mathlib, supply their package directory with `--packages`.
