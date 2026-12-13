# Prime pairs on fixed plane curves

Write $\Phi(x)=x^2+x+1$. Fix a finite set $\mathcal F$ of nonzero polynomials in $\mathbb Z[X,Y]$. Take prime pairs $(q_i,a_i)$ for $0\le i\le L$ with

$$q_i,a_i>N,\qquad X_i=a_i q_i^2\le N^5,\qquad X_{i+1}+1=(a_i+1)\Phi(q_i)\quad(i<L).$$

There are no residue restrictions, and $q_i=a_i$ is allowed.

## One list for all the chains

[Theorem](SigmaCurveAll.lean#L2845). There exist $k>0,C,T$ depending only on $\mathcal F$ such that for each $N\ge T$ a single finite set $S\subset\mathbb Z^2$ satisfies

$$|S|^{12}\le C N^{11},\qquad |S|^{13}\le N^{12}.$$

For any $L$ and any chain as above, assume [there is a segment](SigmaCurveAll.lean#L2802) $j,\ldots,j+k$ with $j+k<L$ in which each pair is a zero of some polynomial in $\mathcal F$. The polynomial may change at every index. Then $(q_{i+1}-q_i,a_{i+1}-a_i)\in S$ for some $i<L$. The [single-polynomial version](SigmaCurveAll.lean#L2855) is convenient for reductions.

In fact a [common list of prime pairs](SigmaCurveAll.lean#L2733) with the same cost hits each such segment, using [both coordinate orders](SigmaCurveAll.lean#L2790). The following row is unique by factorization, so each hit gives a signed difference. The outgoing transition at $j+k$ is the reason for the strict inequality in $j+k<L$.

It remains open whether a fixed curve contains all possible starting pairs for some fixed chain length outside a set of size $O(N^{1-\delta})$ for some $\delta>0$. That condition would be enough. Apply it to consecutive tails, listing the outgoing differences of the exceptional starting pairs and using the theorem for the rest.

## Integral points on one curve

Take $B=\lfloor N^{1/24}\rfloor$. Eventually $B^{24}\le N\le B^{25}$, so [the smaller and larger primes](SigmaCurveAll.lean#L2601) satisfy $B\le x\le B^{42}$ and $y\le B^{75}$ respectively.

The [plane-curve lemma](SigmaCurveAll.lean#L2319) works for any fixed nonzero $P\in\mathbb Z[X,Y]$. Apart from at most $D_P B^{22}$ integral points, all its zeros with $B\le x\le B^{42}$ and $0\le y\le B^{75}$ lie on a fixed finite list of graphs $y=f(x)$ with $f\in\mathbb Q[X]$. Here is how the list can be independent of the scale.

1. For large $x$, the specialization in $Y$ is nonzero. At each root choose a derivative with respect to $Y$ for which this root is simple. A [bound on the next derivative](SigmaCurveAll.lean#L1720) and [a product of distinct primes](SigmaCurveAll.lean#L1779) let us use a prime $p$ between $B^{22}$ and a fixed multiple of it from a list of bounded size. The root stays simple modulo $p$.
2. Fix the derivative, $p$ and the residues of $x,y$. There are only boundedly many residues of $y$ per residue of $x$. [Implicit lifting](SigmaCurveAll.lean#L1631) gives a polynomial expression for $y$ in terms of $x$ modulo each power of $p$ on this class. Evaluate the 80 monomials $x^i y^j$ for $0\le i<40$ and $0\le j<2$ on any 80 rows. The [determinant](SigmaCurveAll.lean#L1252) is divisible by $p^{3160}$, at least $B^{69520}$, and has absolute value at most $80!\,B^{68520}$. Hence [it vanishes](SigmaCurveAll.lean#L1474).
3. These determinants give [one relation](SigmaCurveAll.lean#L1927) $f(x)=g(x)y$ of bounded degree on the entire class, with $f,g$ not both zero. If $g=0$, count roots of $f$. Otherwise [clear the denominator](SigmaCurveAll.lean#L1075) in $P(X,f/g)$. A nonzero result has boundedly many roots, and each $x$ permits boundedly many $y$. If the result vanishes identically, $f/g$ belongs to a fixed finite set of roots in $\mathbb Q(X)$. Where $g(x)=0$, count its roots separately.
4. For a reduced rational function evaluated at integers, [Bézout's identity](SigmaCurveAll.lean#L967) bounds the denominator value whenever the output is integral, after a fixed clearing of coefficients. Thus [only polynomial branches](SigmaCurveAll.lean#L1002) persist to large inputs. Off these graphs the number of points [per residue pair](SigmaCurveAll.lean#L2153) is bounded. [Summing](SigmaCurveAll.lean#L2272) gives the claimed error.

## Two uses of the lemma

Apply it first to the prime pairs in both orders. Away from the exceptional set each pair is $(Q(z),A(z))$ with $z=\min(q,a)$, where $(Q,A)$ comes from a fixed finite family of pairs of rational polynomials and one coordinate is the identity. Call this pair of polynomials a frame.

Two adjacent frames $(Q,A)$ and $(R,D)$ at inputs $z,w$ give the [plane equation](SigmaCurveAll.lean#L2475)

$$D(w)R(w)^2=(A(z)+1)\Phi(Q(z))-1.$$

After [clearing denominators](SigmaCurveAll.lean#L2409) the equation is nonzero whenever the frame at $w$ can occur with positive prime coordinates. Apply the lemma again. Except for another $O(B^{22})$ pairs, $w$ is a polynomial in $z$ from a fixed finite family. Each exceptional $(z,w)$ gives only boundedly many starting pairs since there are finitely many frames. This is the [passage to a path](SigmaCurveAll.lean#L2665) with a fixed finite family of frames and polynomial transitions. The [two exceptional sets together](SigmaCurveAll.lean#L2682) cost $O(B^{22})=O(N^{11/12})$.

## Why such paths have bounded length

If lengths and minimum primes both tended to infinity, an [ultrafilter argument](SigmaCurveAll.lean#L842) would fix the polynomials at each position along a family of samples. Write $z_{i+1}=s_i(z_i)$ and $(q_i,a_i)=(Q_i(z_i),A_i(z_i))$. Each $z_i$ tends to infinity along the filter. Thus the transition becomes a polynomial identity. All polynomials carrying these inputs to unbounded positive outputs have positive degree and positive leading coefficient.

Let $d_i,c_i$ be the degree and leading coefficient of $A_i Q_i^2$. Replacing this product by $(A_i+1)\Phi(Q_i)-1$ [preserves both](SigmaCurveAll.lean#L86). Hence $d_i=d_{i+1}\deg(s_i)$. On a [tail of minimum degree](SigmaCurveAll.lean#L141) every transition is affine. If the degree on this tail is $d$, the slope $\alpha$ accumulated from $i$ to $i+j$ satisfies $\alpha^d=c_i/c_{i+j}$. These positive slopes have only finitely many possibilities, and [a return to the same frame has slope one](SigmaCurveAll.lean#L224).

Choose a [common positive modulus](SigmaCurveAll.lean#L305) $M$ so translating any integer input by $\alpha h$ for $M\mid h$ preserves integrality of any frame values that are already integral. Pigeonhole on the frame and the residue of the input modulo $M$ gives a [return](SigmaCurveAll.lean#L600) with $z_{i+j}=z_i+h$ for a fixed integer multiple $h$ of $M$. The strict increase of $X_i$ rules out $h=0$.

Translate the segment by $th$, scaling the shift by the accumulated slope at each position. For each fixed $t$ the translated coordinates are integral and eventually greater than one. [Unique factorization](SigmaCurveAll.lean#L337) shows that $b x^2=a q^2$ with $b,x>1$ and $a,q$ prime forces $x=q,b=a$. Thus the translated segment [propagates along the actual chain](SigmaCurveAll.lean#L692) even though primality of the translated values was never assumed.

For every fixed $t\ge0$ the input $z_i+th$ is therefore prime along the filter, since one coordinate of the returning frame is the identity. Choose a prime $p>|h|$ and fix the filter residue of $z_i$ modulo $p$. For some $t$ this progression is [divisible by $p$](SigmaCurveAll.lean#L398), yet it eventually exceeds $p$. This contradiction proves the [bounded path theorem](SigmaCurveAll.lean#L874).

## Reproduction

[SigmaCurveAll.lean](SigmaCurveAll.lean) imports only Mathlib. Use [Mathlib for 4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) or [Mathlib for 4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

~~~sh
python3 check-curve.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/mathlib4
~~~

For a Lake dependency add `--packages /path/to/project/.lake/packages`. The script checks the digest, compiles with warnings as errors, compares [153 axiom reports](checks/SigmaCurveAll.axioms.txt) and runs leanchecker. See [4.33.1](checks/curve-4.33.1.log) and [4.34.1](checks/curve-4.34.1.log).
