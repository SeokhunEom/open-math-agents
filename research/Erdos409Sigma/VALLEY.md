# Reading cubic gaps from the observed primes

Use the [quintic walk](BEND.md) with prime pairs $a_i,q_i>N\ge22$, $a_iq_i^2\le N^5$ and $a_i\equiv1\bmod4$ for $i<k$. Take two successive internal reversals $0<i<j<k$, let $h=j-i-1$ be the number of cubic charts between them, and suppose at least $d$ further internal reversals follow $j$.

For **every** such pair, including the last, [the sums satisfy](SigmaValleyPaper.lean#L619)

$$8\mid q_i+a_i,\qquad 16\mid q_l+a_l\quad(i<l<j).$$

For any $r\ge0$ with $2^r\mid h$ and $r+2\le 2^{d+1}$, [the stronger congruences](SigmaValleyPaper.lean#L535) are

$$q_i+a_i\equiv 4h\pmod{4\cdot 2^{r+1}},\qquad q_l+a_l\equiv 8h\pmod{8\cdot 2^{r+1}}\quad(i<l<j).$$

If $\nu_2(h)+2\le2^{d+1}$, they [determine the valuations exactly](SigmaValleyPaper.lean#L581). Put $v_l=\nu_2(q_l+a_l)$. Then

$$v_i=2+\nu_2(h),\qquad v_l=v_i+1\quad(i<l<j).$$

For example, with one further reversal and $h=2$, the readings are $3,4,4$. A [sufficient condition](SigmaValleyPaper.lean#L607) without valuations is $h<2^{2^{d+1}-1}$. The implications are conditional on polynomial identities. They place restrictions on potential charts of a given prime chain, leaving open [termination](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination).

## Proof

Write $\rho=2^r$ and let $u$ be the leading coefficient of the quadratic chart at $i$. The [spacing argument](PULSE.md) shows that $4\rho$ divides $u$ locally at two and $u/4\equiv h\bmod 2\rho$. The contact at $j$ has square divisible by $4\rho$ by [the tail estimate](SigmaValleyPaper.lean#L405).

The incoming constant and linear coefficients there agree with those of $-X$ modulo $16\rho$. This stronger estimate uses the lowest two terms of the transition identity. It propagates back to every intervening cubic, since the ordinary contact is divisible by $4\rho$ and the slope correction is quadratic in it. The cubic coefficient is zero modulo $16\rho$, and the quadratic coefficient divided by $2u$ is odd. At odd $q_l$ this gives $q_l+a_l\equiv 2u\bmod 16\rho$.

At the reversal $i$ the contact equations instead give $Q(X)\equiv uX^2-X\bmod 16\rho$. Thus $q_i+a_i\equiv u\bmod 8\rho$ at odd $a_i$. [Putting the two readings together](SigmaValleyPaper.lean#L447) gives the stated congruences using $u/4\equiv h\bmod 2\rho$. The case $r=0$ uses that every cubic run between successive reversals is even.

## Verification

After the [spacing check](PULSE.md#verification), run

~~~sh
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/SigmaValleyPaper.olean" SigmaValleyPaper.lean
leanchecker --verbose SigmaValleyPaper
~~~

The same source passed these checks on Lean 4.33.1 and 4.34.1, SHA-256 `981dd53b382de19beeadf8d241073912330f82b5498b7d4fd786d15227c9b62c`. The seven axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
