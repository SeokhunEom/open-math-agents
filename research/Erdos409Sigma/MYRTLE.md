# A common exponent for all three primes

This is conditional progress on [R2.H2 of Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). It sharpens the [single-monomial correction](ECHO.md) on the [fifth-power samples](SAIL.md). It leaves open whether any counterexample exists.

## Simultaneous statement

Fix a chain $x$ without a squarefree term, a level $M\to\infty$ and a sampling ultrafilter $u$. Write $U$ for the rational ultrapower and $F$ for the field of logarithmic height $o(\log M)$. Let $S\supseteq F$ have [initial cost](SigmaSequenceFuel.lean) at most $\beta$. For example one may add to $F$ an integer $1\le Z\le M^w$ and take $\beta=w$.

Take a well-ordered collection of [cells](SigmaQuotaCell.lean) at sampled positions $p_i$ of the same orbit. For each fixed $i$,
$$
 X_i=x_{p_i}=a_i(q_i r_i)^2,\qquad
 Y_i=(a_i+1)G(q_i)G(r_i)-1=b_i y_i^2,\qquad G(z)=z^2+z+1.
$$
Here $a_i,q_i,r_i$ are distinct primes in the sample band, $b_i>0$ and $y_i\ge M$ is prime. Each position must satisfy [Starts](SigmaMyrtlePaper.lean#L1727). An ordinary sample suffices. The proof also permits repeated positions when the set of distinct (level, position) pairs has full density in the sense of [SigmaDense](SigmaDenseAll.lean).

Let $E_i=\mathbb Q(S,q_j:j<i)$ and write $\bar E_i$ for its relative algebraic closure in $U$. At each step assume
$$
 X_i\in\bar E_i,\qquad a_i,q_i,r_i\notin\bar E_i,\qquad
 r_i\in\overline{E_i(q_i)}.
$$
[**SigmaMyrtle.simultaneous**](SigmaMyrtlePaper.lean#L1730) gives a constant $C\ge1$ and positive weights $t_i$ with **every finite subsum at most $\beta$**. For each $i$ there is one integer $d_i$ with
$$
 0<|d_i|\le93\,312
$$
and nonzero rational sequences $f_i,g_i,h_i$ with
$$
 q_i^{d_i}/f_i,\quad r_i^{d_i}/g_i,\quad a_i^{d_i}/h_i\in\bar E_i.
$$
The logarithmic heights of the three corrections are respectively at most $Ct_i\log M,Ct_i\log M,4Ct_i\log M$ along $u$. Each correction alone generates the same relative algebraic closure over $E_i$ as $q_i$. See the exact definitions of [Represents](SigmaMyrtlePaper.lean#L1226) and [Recovery](SigmaMyrtlePaper.lean#L1347). A single $C$ works across these choices for fixed $x,u,M$ by [priced](SigmaMyrtlePaper.lean#L1589). There is no uniform positive lower bound on $t_i$ in this result.

## Two projections

[**SigmaCherry.twice**](SigmaCherryPaper.lean#L400) is the algebraic argument. Let $D$ preserve a coefficient field $k$, with
$$
 Dq=q,\quad Dr=sr,\quad Da=-2(1+s)a,\quad s\in k.
$$
Assume that $X=a(qr)^2$ is transcendental over $k$, and every $W=q^m r^n$ with $(m,n)\ne(0,0)$ can be moved by an auxiliary derivation fixing $k$ and $X$. Suppose the monomials $a^i q^j r^l$ in the cube of side $B+1$ are dependent over $k$.

1. Project a relation using $D$. A column with projected exponents $(j-2i,l-2i)$ only needs other columns whose projected differences $(u,v)$ have $u+vs=Dc/c$ for some nonzero $c\in k$.
2. Suppose these differences all lie on the line through $(m,n)\ne(0,0)$. Choose the auxiliary derivation with logarithmic derivative $m^2+n^2$ on $W$. Subtracting the logarithmic derivative of a fixed column, with the appropriate sign, gives a $k$-linear operator whose eigenvalue on a parallel difference is $mu+nv$. A second [projection](SigmaCherryPaper.lean#L223) leaves only zero differences. The remaining relation contradicts independence of the powers of $X$.
3. Thus the first projection gives two [nonparallel differences](SigmaCherryPaper.lean#L271), each coordinate bounded by $3B$. Taking their determinant gives a common nonzero exponent $d$ of absolute value at most $2(3B)^2$, with $Df/f=d$ and $Dg/g=ds$ in $k$.

## Uniformity and cost

* [Poplar](POPLAR.md) supplies the auxiliary derivations. To use it on products of samples, [project](SigmaMyrtlePaper.lean#L267) onto distinct pairs of level and position. In each fibre choose one representative satisfying the longest initial segment of a countable sequence of tests, capped by the level. Nontrivial linear dependence of any finite monomial family over the negligible-height field can be encoded in these tests. This proves [independence](SigmaMyrtlePaper.lean#L538) on the larger array even when positions repeat.
* Suppose proportional gain fails along a sequence of thresholds $\epsilon\to0$. Combine as in [Echo](ECHO.md). In the field of height $O(\epsilon\log M)$ inside the combined moving field, [Wren](YEW.md) gives dependence with $B=72$. The two projections now give [both corrections at once](SigmaMyrtlePaper.lean#L742). Descending the witnesses and arguing by contradiction gives a [uniform multiplier](SigmaMyrtlePaper.lean#L1109).
* In the [one-dimensional case](SigmaMyrtlePaper.lean#L1409), each corrected power is fixed and thus belongs to the preceding algebraic closure. The third correction may be taken as $(fg)^{-2}$. A grid matches the cost to an actual positive contribution. The [simultaneous Jacobian estimate](SigmaFortSummable.lean) bounds the sum.

## Verification

[SigmaCherryMathlib.lean](SigmaCherryMathlib.lean) combines the pure algebra with the earlier Yew development. It passed Lean 4.33.1 and 4.34.1 and both local kernel replays with identical 178 axiom reports. Use it on its own to avoid redeclaration. The two new application files passed individual Lean 4.34.1 compilation and kernel replay with 88 axiom reports. The [pinned environment](README.md#reproduction) for the full theorem includes OpenAI Math. This command checks its 916 modules and 2,576 selected applications.

~~~sh
python3 -u check_myrtle.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
