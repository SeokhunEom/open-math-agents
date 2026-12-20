# Recovering a factor on an algebraic curve

This is a conditional step toward [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). The full Lean proof is in [SigmaLarchPaper.lean](SigmaLarchPaper.lean) and imports only Mathlib.

## Result

Let $F$ be a field of characteristic zero. Let $L$ be a finite extension of $K=F(X)$ and $B$ the integral closure of $F[X]$ in $L$. Use a multiplicative nonarchimedean valuation $v$ with values in the nonnegative reals, trivial on $F$, with $v(X)>1$. Assume the following.

* An element $b$ of $B$ with $v(b)\le 1$ belongs to $F$.
* For $D$ extending $d/dX$, every nonzero $z$ in the $B$-span of $D(B)$ satisfies $v(z)v(X)>1$.

Then $B$ is a polynomial ring in a single parameter over $F$, in particular a principal ideal domain. The formal statements `SigmaLaurel.parameter` and `SigmaLaurel.pid` give the generation and principal ideal steps respectively.

**Factor recovery** (`SigmaLaurel.recover`). Embed $L$ and a domain $R$ in a common field with $B\subseteq R$ and $R^\times\subseteq L$. Suppose
$$
X=a z^2,\qquad z\ne0,\qquad e/f\in L,\qquad z\mid ef,\qquad (a,ef)=(e,f)=1
$$
in $R$, with coprimality understood in the Bézout sense. Then $a\in L$. The Lean statement uses a cross-product equation for the ratio and allows any submodule containing $D(B)$ that satisfies the displayed valuation bound.

For the mixed transition $X=a(qr)^2$, the intended ratio is $q^m r^n$ with nonzero integers $m,n$. Put positive powers in the numerator and negative ones in the denominator. A relation over a small coefficient field between $X$ and this ratio would provide a candidate curve. Applying the theorem to that curve still requires the arithmetic differential bound and the ring and valuation hypotheses. The result does not establish termination.

## Proof outline

1. **Trace dual.** `SigmaLarch.different` puts every element of the trace dual of $B$ into the span of derivatives. For a prime above an irreducible $p$, the traces of positive powers of an integral multiple of $p$ times a dual element vanish modulo $p$. Reducing all conjugates forces that multiple to vanish at the prime. Differentiating a local uniformizer expansion of $p$ gives the assertion since $p'$ is a unit there.
2. **Approximation.** `SigmaLinden.reach` proves that every $x\in L$ has $b\in B$ with $v(x-b)<1$. Start with a basis and its trace dual. For a dual vector $z_i$, expand a trace-one vector divided by $z_i$. The $i$th coefficient is one. Subtract polynomial parts of the other coefficients by a change of basis. The differential bound lets us lower large basis values, after which rounding the coordinates suffices.
3. **A generator.** `SigmaLaurel.bound` proves a uniform gap above one via independence of powers of different values modulo the value group of $K$. Divide by an element of least value above one and approximate the quotient. The remainder is constant. Iteration yields polynomial generation.
4. **A gcd.** Write $e/f=g/h$ in coprime form over $B$. After mapping into $R$, both products $gh$ and $ef$ divide each other. A generator of $(X,(gh)^2)$ in $B$ therefore maps to an associate of $z^2$ in $R$. The complementary factor is an associate of $a$.

## Recheck

With a matching Mathlib checkout, run

~~~sh
lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SigmaLarchPaper.olean SigmaLarchPaper.lean
lake env bash -ec 'export LEAN_PATH=.:$LEAN_PATH; leanchecker -v SigmaLarchPaper'
~~~

The same source passed local compilation and kernel replay on Lean 4.33.1 and 4.34.1. The 58 printed axiom reports agree. SHA-256 of the Lean file is `4b8e949610c9e2391a6d126822725336f5dc504e59be85668adda5e098cea353`.
