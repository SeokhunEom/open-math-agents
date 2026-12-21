# How closely two constant runs can follow each other

Put $x_0>1$ and $x_{i+1}=\sigma(x_i)-1$. Assume every unitary divisor of every term is congruent to $0,1,4$ or $9$ modulo $12$. The aim of [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) is to find a squarefree term.

Write $c_i$ for the product of the prime powers in $x_i$ with exponent at least two. Equivalently [take](SigmaRotorAll.lean#L273) $c_i=\gcd(x_i,(x_i/\operatorname{rad}(x_i))^2)$. For $c>1$ define
$$
h(c)=\frac{c(\sigma(c)-1)}{\sigma(c)-c}.
$$

## Local bound

Suppose no term is squarefree. Consider a finite interval of repeated parts
$$
a^r\, w_1\ldots w_\ell\, b^s
$$
where the exponents here denote lengths of constant runs. Assume $h(w_j)\le h(a)$ for every $j$ and $h(b)\le h(a)$. Take **any** $p>1$ dividing both $\sigma(a)$ and $b$. Then [**SigmaRotor.direct**](SigmaRotorAll.lean#L1188) gives
$$
\min(r,s)\le \big(1+\lfloor\log_p(2a^6)\rfloor\big)(\ell+2).
$$
Thus a fixed pair with this divisor relation cannot have both runs arbitrarily long at a bounded distance unless the intervening part exceeds the initial center. Neither a bound on the whole sequence of repeated parts nor an assumption about the complexity of the word is needed. The result does not exclude other patterns of growth, and R2.H2 remains open.

For $r,s\ge3$ there is a [stronger product estimate](SigmaRotorAll.lean#L993) under the strict inequality $h(b)<h(a)$,
$$
\gcd(\sigma(a)^r,b^s)\le 2^{\ell+2}\left(ab\prod_{j=1}^{\ell}w_j\right)^3.
$$

## Why the lengths occur only on the left

An integral transition $D x'=A x+Y$ with $A>D$ has fixed point $-Y/(A-D)$. Write $M(x)=(A-D)x+Y$. The [identity](SigmaRotorAll.lean#L502) $D M(x')=A M(x)$ shows that the final mass of a length-$r$ run is divisible by the reduced numerator to power $r$, and the initial mass by the reduced denominator to power $r$.

For $c_i<x_i$ the remaining factor is a single prime, and [the transition](SigmaRotorAll.lean#L810) has $D=c_i$, $A=\sigma(c_i)$ and $Y=c_i(\sigma(c_i)-1)$. If $c_i=x_i$ use $D=c_i$, $A=\sigma(c_i)-1$, $Y=0$. This only lowers the center. In a run of at least three identical parts the [first two labels recur](SigmaRotorAll.lean#L446), so even its first term has a simple prime factor. Strict growth handles the remaining terms. [The slope is reduced](SigmaRotorAll.lean#L895) since $\sigma(c_i)$ divides $x_{i+1}+1$ and $c_i$ divides $x_{i+1}$.

Compose the intervening maps to give $D z=A y+Y$. Set $d_c=\sigma(c)-c$ and $t_c=c(\sigma(c)-1)$. The [two masses](SigmaRotorAll.lean#L567) imply
$$
 A t_a d_b \equiv (D t_b+Y d_b)d_a\pmod{\gcd(\sigma(a)^r,b^s)}.
$$
The [center comparison](SigmaRotorAll.lean#L699) gives strict inequality between the two sides. The bound on the intervening centers persists through [composition](SigmaRotorAll.lean#L623), and a shared factor $p>1$ [excludes equality](SigmaRotorAll.lean#L1143) of the endpoint centers. Bounding each coefficient by the product of the individual sizes gives the estimate. Finally $c\le h(c)\le c^2$ gives [the logarithmic version](SigmaRotorAll.lean#L1107).

## Checking

Use a built Mathlib checkout matching the Lean binary.

~~~sh
python3 check-rotor.py --lean "$(lean --print-prefix)/bin/lean" --mathlib /path/to/mathlib --packages /path/to/.lake/packages
~~~

The [checker](check-rotor.py) verifies the source digest and [65 axiom reports](checks/SigmaRotorAll.axioms.txt), compiles in an empty directory with warnings as errors and both implicit options off, and replays the result using the Lean kernel checker. See the logs for [Lean 4.33.1](checks/rotor-4.33.1.log) and [Lean 4.34.1](checks/rotor-4.34.1.log).
