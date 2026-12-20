# A polynomial constraint on a balanced prime split

This is a partial result for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). It strengthens [the logarithmic relation](ECHO.md) in the case where a three-prime transition contributes very little to the arithmetic Jacobian estimate.

Write $G(t)=t^2+t+1$ and consider
$$
 X=a(qr)^2,\qquad Y=(a+1)G(q)G(r)-1=b y^2.
$$
Work in the rational ultrapower $U$ for an ultrafilter $u$ on $\mathbb N$, with a fixed integer scale $M\to\infty$. The assertions on integer samples are eventual along $u$.

## Result

Take [balanced cells](SigmaQuotaCell.lean). Thus $a,q,r$ are distinct primes between $M$ and $M^{1+1/d}$ for the [fixed exponent](SigmaQuotaDegree.lean) $d\ge1000$, $b$ is a positive integer and $y\ge M$ is prime. There is no coprimality condition on $y$ relative to the inputs. Take an intermediate field $H$ of $U/\mathbb Q$ containing the three inputs and preserved by a derivation $D$ with
$$
 DX=0,\quad Dq=q,\quad Dr=sr,\quad s\ne0,-1.
$$

[**SigmaWren.alternative**](SigmaWrenPaper.lean#L711) gives a constant $C\ge1$ depending only on the scale and ultrafilter. For every $0<\varepsilon<1$ with $C\varepsilon<2$ and every such split, at least one of the following holds.

* Some choice of [four charts](SigmaQuotaOffer.lean) in $H$ yields more than $\varepsilon\log M$ of gain.
* There is a **nonzero polynomial** $P\in H[A,Q,R]$ of degree at most **72 in each variable** with $P(a,q,r)=0$. Every coefficient has logarithmic height at most $C\varepsilon\log M$. The [Lean formulation](SigmaWrenPaper.lean#L440) uses an array of coefficients indexed by a cube.

The coefficient bound is linear in the permitted error, uniformly in $H,D$ and the inputs. It need not be negligible for fixed $\varepsilon$. The result does not provide a lower bound for the gain in the second case. Termination remains open.

## Why the residue ideal has to move

The [algebraic part](SigmaYewPaper.lean#L1180) uses only Mathlib and local modules based on Mathlib. Work over a characteristic-zero field $F$ in a domain $K$ with a derivation $D$ preserving $F$ and a residue map $\phi:K\to L$ over $F$. Suppose
$$
 Dq=q,\quad Dr=sr,\quad Da=-2(1+s)a,\quad 0\ne s\in F,\quad \phi(Y)=0.
$$
At least one of $q,r$ has nonzero residue. Whenever an input $x$ agrees with $c\in F$ in residue, $x-c$ is nonzero and generates the kernel. In the case of $q,r$ any quotient $Y/(x-c)$ then has residue zero. These are the [first and higher order hypotheses](SigmaYewPaper.lean#L1058).

Assume for contradiction that the kernel is preserved by $D$.

1. Compare any two embeddings of the residue field into a common algebraically closed extension over $F$. For either embedding, apply the Taylor map $\sum_n\phi(D^n x)T^n/n!$. It kills the kernel, carries $X$ to a constant, and sends each input to a series determined up to constant scaling when the embedding varies.
2. For a base with nonzero residue the series is transcendental over the constant field. To prove [rigidity of its scale](SigmaYewPaper.lean#L248), call the transformed triple $a,x,y$. At a valuation over either root of $G(x)$, one has $|x|=1$ and $|a+1||G(y)|>1$. The bound $|a y^2|\le1$ forces $|a|>1>|y|$ or $|y|>1>|a|$. Consequently rescaling by nonzero constants preserves the two outside absolute values. The rescaled base also specializes to a root. Only the identity scaling preserves both roots. Thus the embeddings agree, and [descent](SigmaYewPaper.lean#L619) gives [residue representatives](SigmaYewPaper.lean#L691) $A,Q,R\in F$ satisfying $(A+1)G(Q)G(R)=1$.
3. Use the base with nonzero residue, say $q$. Put $a-A=B(q-Q)$ and $r-R=Z(q-Q)$. The two ratios have nonzero residue. They need not belong to $F$. Since $Y/(q-Q)$ has zero residue, so does
$$
 B G(Q)G(R)+(A+1)(2Q+1)G(R)+(A+1)G(Q)(2R+1)Z.
$$
The assumed stability lifts the rates to $A,Q,R$ and gives $DB=(-3-2s)B$, $DZ=(s-1)Z$. The displayed expression must vanish under the Taylor map.
4. The quantities $BZ^2Q^5, AZ^2Q^4, BR^2Q^3$ are differential constants. At a valuation over a root of $G(Q)$ these give $|B||Z|^2=1$, $|B|=|A|$ if $A\ne0$ and $|Z|=|R|$ if $R\ne0$. As $|A+1||G(R)|>1$, we get $|B|\le|A+1|$ and $|(2R+1)Z|\le|G(R)|$. Since $|2Q+1|=1$ and $|G(Q)|<1$, the middle term strictly dominates the others. This [contradicts vanishing](SigmaYewPaper.lean#L850).

Thus some $t$ has $\phi(t)=0$ and $\phi(Dt)\ne0$. Under the valuation ring hypotheses and an order bound of 216, the [dimension estimate](SigmaContactDependence.lean) now always yields a [polynomial relation](SigmaYewPaper.lean#L1215).

## Returning to the split

* Failure of the gain bound gives the [small slope](SigmaQuotaPrime.lean), [derivative height control](SigmaQuotaHeight.lean) and [local integrality and criticality](SigmaQuotaWindow.lean). For a hypothetical sequence of failures with $\varepsilon\to0$, combine the samples as in [ECHO](ECHO.md). Take as $F$ the elements of the combined $H$ of height $O(\varepsilon\log M)$ and use the part of $H$ integral at $y$ for $K$.
* An input cannot equal such a coefficient, and the [height of the difference](SigmaWrenPaper.lean#L94) is too small to allow divisibility by $y^2$. This gives [all order hypotheses](SigmaWrenPaper.lean#L200) even when $y$ is an input prime. The monomial span has height at most $(216\cdot1.001+o(1))\log M$, so no nonzero member can vanish to order 217.
* Use [dependence](SigmaWrenPaper.lean#L320) over $F$, then [split the finite coefficient array](SigmaWrenPaper.lean#L496) back into individual samples. A single height multiplier suffices for all its entries. The [uniform bound](SigmaWrenPaper.lean#L658) follows by contradiction.

## Verification

Use the [pinned versions](README.md#reproduction). The checker verifies the import closure, source hashes, axiom reports and kernel replays.

~~~sh
python3 -u check_yew.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 3
~~~
