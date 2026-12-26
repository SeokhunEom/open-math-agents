# The surviving degree and the fifth-power band

Consider the [prime-chain conditions](SigmaAffinePrime.lean#L21) for $0\le i\le K$ in [Erdős 409, R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2).
Write $X_i=A_i Y_i^2$ with distinct primes $A_i,Y_i>N$, $A_i\equiv1\bmod12$, $Y_i\equiv2\bmod3$, and $X_i\le N^5$. Require $X_{i+1}+1=(A_i+1)(Y_i^2+Y_i+1)$ at every edge.

Suppose $8\le D$, $D^{2048}\le N$ and each edge has a relation
$$
d_iY_{i+1}=u_iY_i+v_i,\qquad d_i u_i\ne 0,\qquad \max(|d_i|,|u_i|,|v_i|)\le D
$$
with integers $d_i,u_i,v_i$. There is an absolute threshold $J\ge4$. For $K\ge J$, at every index with $i+2\le K$ we have

$$
Y_i^3 < D^{600} A_i,\qquad N^5 < D^{600} X_i,\qquad Y_i < D^{120}N.
$$

See [SigmaQuarticBand.band](SigmaQuarticBandAll.lean#L66). In particular, for $D=N^{o(1)}$ along chains with both $K,N\to\infty$, the interior exponents relative to $N$ tend uniformly to $5$ for $X_i$, $1$ for $Y_i$, and $3$ for $A_i$.

The [affine lift](PHALAROPE.md) gives a row of cofactor polynomials of one common degree. On sufficiently long paths the degree is two or three. Degree two gives [integral quartic paths of absolutely bounded length](TERN.md). Thus [only degree three survives](SigmaQuarticBandAll.lean#L17). A deficit $D^{600} A_i\le Y_i^3$ would lower the degree, giving the first inequality above. Multiply it by $Y_i^2$ and use $N<Y_i$ and $X_i\le N^5$ to get the other two.

The proof does not supply the affine relations. The possible cubic cofactor paths and the general termination problem remain open.

## Reproduction

Using the [pinned dependencies](README.md#reproduction), run

~~~sh
python3 -u check_sanderling.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~

The [independent run](checks/sanderling.log) rebuilt and replayed 916 OpenAI Math modules and 89 selected applications on Lean 4.34.1. It matched 2,256 axiom reports, including three in this file.
