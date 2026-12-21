# A descent for the cubic attached to two repeated prime squares

Consider the polynomial
$$
D(q,r)=(q+1)r^2+(q^2+q+1)(r+1).
$$
For distinct primes, $D(q,r)=\sigma(q^2r^2)-q^2r^2$. The [long block condition](SPOKE.md) for the repeated part $q^2r^2$ in [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) forces $\operatorname{rad}(D)$ to divide $q^2r^2-1$. This leads to a question about the roots of $D(X,R(X))$ when $R$ is a polynomial with rational coefficients.

[**SigmaDipper.rational_zero**](SigmaDipperAll.lean#L685) proves that the only affine rational zero of $D$ is $(-1,-1)$. In particular, the only possible rational root of the polynomial above is $-1$, which requires $R(-1)=-1$. The result concerns the zero locus over the rationals. The support condition for positive integers and termination are separate questions.

## The argument

At a zero put $s=q+r$. Then $s\ne1$ and
$$
(s-1)(q-r)^2=(s+2)(s^2+s+2).
$$
Set $t=(s+2)/(s-1)$. We have $t(4t^2+t+4)=(3(q-r)/(s-1))^2$. We show that every positive rational $t$ on this cubic is $1$, which is impossible for finite $s$. Therefore $t=0$ and $q=r=-1$.

1. The [primitive model](SigmaDipperAll.lean#L158) has $t=a^2/b^2$ with positive coprime integers $a,b$ and
   $$
     w^2=4a^4+a^2 b^2+4b^4 .
   $$
   The numerator and denominator of $t$ can only fail to be squares at $2$. Reduction modulo $16$ rules out the obstruction.
2. If $a\ne b$, [choose a model](SigmaDipperAll.lean#L293) with even numerator base and odd denominator base, with the sum of their squares at most $2w$. For two odd bases, replace $t$ by $(w-3ab)/(w+3ab)$. This gives a new positive rational point, and its two bases cannot both be odd by reduction modulo $4$. Swap if necessary.
3. For even $a$ and odd $b$ the number $8a^2+b^2+4w$ is [a square](SigmaDipperAll.lean#L424), say $z^2$. Its product with $4w-8a^2-b^2$ is $63b^4$. Multiplying the second factor by $7$ makes the product a square. The new common divisor divides $441$, and the first factor is $1$ modulo $8$, so its common divisor with the second factor is itself a square.
4. The [halving identities](SigmaDipperAll.lean#L500) give a new point from $(2a^2+w+za)/(2b^2)$. Its primitive model $(x,y,k)$ satisfies $x>y$ and $b(x^4-y^4)=kaxy$. First $xy\mid b$. Modulo $kxy$ we now have $bx^4=by^4$ and $bk^2=0$. Eliminating $x^4$ using the quartic gives $63by^8=0$. Interchanging $x,y$ gives $63bx^8=0$. Coprimality proves the [denominator bound](SigmaDipperAll.lean#L547) $kxy\mid 63b$.
5. Checking the quartic for $0<y<x<8$ rules out those small values. Consequently $k(xy)^2\ge2x^4\ge8192>2\cdot 63^2$, whence $2k<b^2$. Applying step 2 to $(x,y,k)$ now [strictly decreases](SigmaDipperAll.lean#L617) the sum of the squares of the bases. This proves the descent.

## Verification

The standalone Mathlib proof compiled with warnings treated as errors and passed independent kernel replay on Lean 4.33.1 and Lean 4.34.1. The 36 axiom reports agreed. Run

~~~sh
python3 check-dipper.py --lean /path/to/lean --mathlib /path/to/built/mathlib
~~~

Pass `--packages` when the Lake packages are outside the Mathlib checkout.
