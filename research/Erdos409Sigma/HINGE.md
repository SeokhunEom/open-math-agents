# A logarithmic bound for a cubic cofactor

For a chain of $k$ transitions let $(q_i,a_i)$ be pairs of primes greater than five, both less than $2^d$. Assume $a_i\equiv1\bmod4$ for $i<k$. Suppose $P_i$ is a rational cubic with $P_i(q_i)=a_i$. For each step require an affine map taking $q_i$ to $q_{i+1}$, written $Y=m_i(X-w_i)$, with $m_i\ne0$, such that

$$(P_i(X)+1)(X^2+X+1)=P_{i+1}(Y)Y^2+1$$

identically. Then [SigmaHinge.Graphs.bound](SigmaHingePaper.lean#L1461) gives $k\le32d+56$. In the box $a_iq_i^2\le N^5$ with both primes greater than $N\ge5$, [the walk bound](SigmaHingePaper.lean#L1518) is $32\lfloor\log_2(N^3)\rfloor+88$. No bounds on rational coefficient heights are needed.

This treats one orientation of [quintic paths](RIGIDPATHS.md). It leaves open mixed paths with quadratic bases and linear cofactors, and the larger termination question in [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination).

## The slopes

All local statements use the prime two. Put $D(X)=X^2+X+1$, $S=1/D$, $H=-S'$. The polynomial $D$ has no zero modulo two. Write $q,r$ for consecutive prime bases and $P,Q$ for the corresponding cubic charts. The double zero at $w$ forces $P(w)+1=S(w)$ and $P'(w)=-H(w)$. With $L,B$ the cubic and quadratic coefficients of $P$, write

$$V=L/m^2,\qquad U=(B+(q+2w)L)/m^2.$$

Then $Q(r+mv)=(U+Vv)D(q+v)+A-Cv$, where $C=H(w)/m^2$ and $A$ is constant. Both $U,C$ are locally integral. If $m$ is even, $C$ is even and $U/2$ is a unit.

Let $y$ be the next contact and $v=(y-r)/m$. The value and derivative equations at $y$ [yield two tests](SigmaHingePaper.lean#L502).

* If $v$ and $y-r$ are both even, the equations imply $U+A$ is even, contradicting the odd value at $r$.
* If $v$ has a pole, $U/2$ is even.

Consequently an even slope forces $v$ to be a unit. The value equation forces $V$ to be a unit as well. If $n$ is the next slope, [the product $mn$ is a unit](SigmaHingePaper.lean#L706). Conversely a slope with a pole must be preceded by an even slope whenever a predecessor is present.

## A pair cannot recur

The [center](SigmaHingePaper.lean#L758) $z=B/L+5q$ evolves by $z'=m(z+1)$. Before the exceptional pair $m,n$, the quantity $mz$ is even. Two steps later $mz''$ is a unit. The two-step change in the leading coefficient is multiplication by $(mn)^{-5}$. Thus from then on there exists an even $a$ such that $L/a^2$ and $az$ are both units. This property persists at ordinary unit slopes and [precludes another contraction](SigmaHingePaper.lean#L839). It follows that $2l+3$ consecutive transitions always [contain a stretch of $l$ unit slopes](SigmaHingePaper.lean#L923).

## Four phases

On this stretch, after discarding an end, $E=L/2$, $G=B/2$, $b=(m-1)/2$, $c=w/2$ are integral at two. The leading coefficient equations give $E'=E$ and $G'=G+E$ modulo two. In particular, two steps restore both residues. The lower coefficients give $b=-G-E+2R$, $c=G+2T$ with corrections given by integral operations and inverses of units.

The [two-phase induction](SigmaHingePaper.lean#L1313) applies the [quartic difference method](OAR.md) on each parity separately. Each additional order requires two spare transitions. Taking every fourth value gives a polynomial description on four phases. With $16d+27$ unit steps the [translated-cycle obstruction](SigmaHingePaper.lean#L1378) applies, proving the bound.

## Verification

Run the [six-file check](OAR.md#verification) and then, in the same shell,

```sh
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/SigmaHingePaper.olean" SigmaHingePaper.lean
leanchecker --verbose SigmaHingePaper
```

Lean 4.33.1 and 4.34.1 passed with identical source, SHA-256 `b0b9749d0636c9ff21020f5c5e932381431ff07674f8d4ae2f6893fef87b0ea8`. All seven printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.
