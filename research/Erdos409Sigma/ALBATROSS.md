# Uniform size bounds for quartic paths

Take a [SigmaPetrel.Path](SigmaPetrelPaper.lean#L311) with $n+1$ transitions. Write $Q_i$ for its integral linear base with nonzero slope $c_i$, and $A_i$ for its integral quadratic cofactor. They satisfy
$$
A_{i+1}Q_{i+1}^2+1=(A_i+1)(Q_i^2+Q_i+1).
$$
The leading coefficient $L$ of $A_iQ_i^2$ is common. At the same natural argument the samples $q_i,a_i$ are primes with $q_i\equiv2$ and $a_i\equiv1\bmod3$, $a_i\ge3$, $\gcd(c_i,q_i)=1$ and $|L|<\min(q_i^2,a_i^2)$. See the exact [site](SigmaHollyPaper.lean#L130) and [sample](SigmaPetrelPaper.lean#L141) hypotheses.

## Results

* For any fixed positive integer $r$, all sufficiently long paths satisfy $q_i^{2r-1}<a_i^r<q_i^{2r+1}$ at **every** $1\le i\le n+1$. The lower inequality in [uniform_balance](SigmaAlbatrossAll.lean#L1047) is multiplied by $q_i$ to avoid subtraction of natural exponents. The length threshold depends only on $r$. The earlier [square-order result](SigmaRedpollAll.lean) required skipping an initial segment depending on the precision.
* On all sufficiently long paths [positive_slopes](SigmaAlbatrossAll.lean#L1151) gives $c_{i+1}/c_i>0$ even on the first transition.

Here is a quantitative form of the first assertion. Write $A_i=b_i Q_i^2+\ell_i Q_i+k_i$, so $b_i=L/c_i^4$. Put
$$
m_i=c_{i+1}/c_i,\quad w_i=q_i-q_{i+1}/m_i,\quad D_i=w_i^2+w_i+1,\quad U_i=b_iD_i^2.
$$
To measure variation put $g_i=\gcd(|c_i|,|c_{i+1}|)$ and use [the cost](SigmaGannetPaper.lean#L336)
$$
V=\prod_{i=0}^{n-1}\frac{g_i g_{i+1}}{\gcd(g_i,g_{i+1})^2}.
$$
Thus each factor is the product of numerator and denominator of the reduced ratio of adjacent slope gcds. For any $r\ge1$, [precise](SigmaAlbatrossAll.lean#L935) and [cost_le](SigmaAlbatrossAll.lean#L798) give $L>0$ and a single rational $R\ge2$ with $R^r\le V\le L$ once the path is long enough. For all $1\le i\le n+1$,
$$
1/R\le b_i\le R,\qquad |\ell_i|+|k_i|\le R.
$$
For $1\le i<n+1$ we also have $D_i\le R$ and $1/R\le U_i\le R$.

## Why the initial segment can be recovered

Suppress the index and denote the next row by a prime. [Matching coefficients](SigmaAlbatrossAll.lean#L138) gives
$$
k'm^2D^2=(U-3)D+3,\qquad \ell'm^3D^2=(2w+1)(U-1).
$$
Use a bound $H\ge1$ on the next row of the form $(\ell')^4\le H(b')^3$ and $(k')^2\le Hb'$ when $k'\ge0$. These bounds respect the change of base. If $U$ is large the first identity forces a large positive constant. If $U$ is small the second identity detects it unless $2w+1$ is small, in which case the constant is positive again.

The [backward estimate](SigmaAlbatrossAll.lean#L171) yields $U\le6H$, $64HU\ge1$, and the same coefficient bounds at the preceding row with $50000H$. It also bounds $(k')^2$ for either sign. This last fact gives [control of the contact](SigmaAlbatrossAll.lean#L235) from the second row onwards.

Separately, the [common divisor on a suffix](SigmaAlbatrossAll.lean#L506) gives $L=G^4M$ with $(1000|M|)^{2^s}\le V$ after skipping a number of rows depending only on $s$. The backward propagation costs a fixed factor for fixed $s$, while $V$ itself must tend to infinity with the length by [the finite chart argument](SigmaLoftAll.lean). This absorbs the fixed loss and gives the bounds at arbitrary precision. Finally, $|a_i-b_iq_i^2|\le Rq_i$ and $q_i^2>L$ convert them to the asserted powers.

These restrictions still allow finite paths of unbounded length in principle. An absolute length bound, the passage to arbitrary runs of prime pairs, and [Erdős 409 R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) remain open here.

## Reproduction

The proof uses Mathlib. Run the checker in this directory with the matching built Mathlib tree. Use the optional packages flag when dependencies live outside Mathlib.

~~~sh
python3 check-albatross.py --lean /path/to/lean/bin/lean --mathlib /path/to/mathlib4
~~~

The [4.33.1 log](checks/albatross-4.33.1.log) and [4.34.1 log](checks/albatross-4.34.1.log) record separate builds and kernel replays. The checker contains a version-specific proof rewrite in the earlier SigmaIvy.light for Lean 4.33.1. The statement and the new file are identical on both versions.
