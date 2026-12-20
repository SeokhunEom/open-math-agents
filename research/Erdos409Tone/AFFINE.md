# A finite set of affine rules for successive prime pairs

[**SigmaHelm.affine**](SigmaHelmPaper.lean#L1157) proves the following obstruction for the prime chains in [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2).

Fix natural numbers $d,j$. For $0\le i\le L$ let $a_i,q_i$ be primes in $(M,M^d]$ with $q_i\equiv2\bmod3$. Suppose that at each transition

$$
a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1).
$$

Choose $j$ affine maps of the plane over a field of characteristic zero. If each consecutive pair of points $(a_i,q_i),(a_{i+1},q_{i+1})$ is related by one of these maps, **$L\le B(d,j)$**. The maps can be chosen after seeing the whole chain, with no restriction on which map applies where. The bound is independent of the field and the coefficients. The proof also applies to predicting the two differences by affine forms, since one can add the identity map.

For one input pair this removes the remaining small-prime restriction in the [previous result](SCALE.md). The bound is ineffective. To use it for termination one would still need a way to force such descriptions or to handle chains without them.

## The key finite set

Use a recurrent sample of longer and longer chains as in [the moving-rule theorem](MOVING.md). Work over the ordered field $L_0=\mathbb Q^{\mathbb N}/v$. Write $K$ for the [subfield](SigmaHelmPaper.lean#L37) of classes with representatives invariant under the sampling shift, of rational height at most $M^e$ for some fixed $e$. There are three preliminary points.

* A rational linear projection fixing $1$ reduces the original field to $\mathbb Q$. In the sample, a $K$-linear retraction onto $K$ [preserves every successful evaluation in the box](SigmaHelmPaper.lean#L176) on a single set in $v$. If it failed, choose a failed evaluation as a function of the two rules and the scale. This makes the input and output invariant and of bounded height, so linearity of the retraction gives a contradiction.
* The states $a_iq_i^2$ are strictly increasing. Each is [transcendental over $K$](SigmaHelmPaper.lean#L419), since a polynomial over $K$ vanishing at one state would vanish at arbitrarily late states by recurrence.
* The $K$-spans of $(a_i,q_i,1)$ decrease by inclusion. Whenever a triple is independent, the [valuation at the observed cofactor](SigmaHelmPaper.lean#L366) is trivial on $K^\times$. Indeed, a bounded-height invariant integer has only boundedly many prime factors above $M$. Each such factor in the sample can be represented by an invariant function, by repeatedly choosing and dividing out a large prime.

At an input $(a,q)$ let $(y,x)$ be the observed next point and $(b,z)$ another prediction from the rules satisfying

$$
yx^2=bz^2=(a+1)(q^2+q+1)-1.
$$

The [candidate ratios](SigmaHelmPaper.lean#L576) $x/z$ form a **finite set across all standard times**. Here is the geometric part of the proof.

1. Treat the four outputs as affine forms over $K$. If the two bases are proportional their ratio is fixed. If both cofactors lie in their span then the product identity gives a nonzero polynomial of degree at most three for the ratio. Otherwise, possibly exchanging the outputs, write $b=cx+dz+fy$ in the basis $x,z,y$. Put $T=x/z$. Then

   $$(T^2-f)y/z=cT+d.$$

   An [algebraic ratio](SigmaCantoPaper.lean#L1383) must satisfy $T^2=f$ in this case. Otherwise $a/z,q/z,1/z$ are all algebraic, contradicting transcendence of the input state.

2. A transcendental ratio forces independence of $a,q,1$. Consider three occurrences in increasing order for the same two rules. Independence at the second implies independence just after the first. At the first, the cofactor valuation gives value one to both bases and value strictly less than one to both cofactors in the multiplicative norm. This follows from integrality of the competing pair and the single factor of the cofactor prime. It [implies](SigmaCantoPaper.lean#L978) $d^2\ne c^2 f$. Otherwise cancelling a common linear factor gives $y(cx-dz)=c^2z^2$, contrary to the valuation. The case $c=d=0$ already gives an algebraic ratio.

3. With $W=T^2-f$ and $N=cT+d$, the homogeneous coordinates $[x:z:y]$ are $[TW:W:N]$. Substitution into the homogeneous transition shows that its cubic is divisible by $W^2$. Since $N,W$ are coprime, the coefficient of $y^3$ and both coefficients of $y^2$ times a base vanish. Thus $[0:0:1]$ is singular. The derivative in the input cofactor direction is $q^2+qo+o^2$ with $o$ the homogenizing coordinate. It vanishes only at $q=o=0$ over an ordered field. This [forces](SigmaCantoPaper.lean#L373) $1=\alpha x+\beta z$ and excludes $f=0$. The normalization holds as an identity of the forms and persists at both later occurrences.

4. Any later triple lies in the span of the first. Comparing the cubic at these two triples [leaves at most two possible states](SigmaCantoPaper.lean#L807). In detail, preservation of the singular direction gives $x'=ix+jz$ and $z'=lx+mz$. Preservation of the tangent cone gives $(j,m)=\pm(fl,i)$. In the positive case, reducing the identity modulo $W$ forces $(lT+i)^3$ to be constant modulo $W$, so $l(3i^2+fl^2)=0$. Normalization gives $fl^2=(i-1)^2$, hence $l=0$ and $i=1$. The negative case is uniquely determined by normalization. The product $yx^2$ is determined by the two bases. Strict increase therefore [rules out three occurrences](SigmaCantoPaper.lean#L1566).

## Finishing the proof

For each candidate ratio that fails to be a unit at some prime at most $M$, [select one witness](SigmaHelmPaper.lean#L633). The simultaneous local tests from the previous result now force every competing prediction at a first disagreement to be integral at all primes up to $M$. The common denominator estimate treats the larger primes. The ordinary size estimate excludes square factor one and the congruence at three selects its sign. This [recovers the entire translated chain](SigmaHelmPaper.lean#L812), contradicting the linear recurrence obstruction.

## Verification

Use the same environment after [checking the denominator theorem](SCALE.md#verification).

~~~sh
for file in SigmaCantoPaper SigmaHelmPaper
do
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" || exit 1
  leanchecker --verbose "$file" || exit 1
done
~~~

Both sources passed on Lean 4.33.1 and 4.34.1. All twelve printed axiom lists are contained in the usual set of propositional extensionality, classical choice and quotient soundness.

| Source | SHA-256 |
| --- | --- |
| SigmaCantoPaper.lean | 4dfa5ff280de23630debc9140a4577b43e61c3be669b3d9a924ac11feb61999f |
| SigmaHelmPaper.lean | 35189103bfef5d7e3ded144d43ba396d53f9b16b117301eff76b2c2b5dc64383 |
