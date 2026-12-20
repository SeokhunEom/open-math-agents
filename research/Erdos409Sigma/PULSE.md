# Shared divisibility of cubic runs

Consider the [quintic walk](BEND.md) with $a_i,q_i>N\ge22$, $a_iq_i^2\le N^5$ and $a_i\equiv1\bmod4$ before the last row. Call an internal quadratic base chart a reversal. Write $h$ for the number of cubic cofactor charts between two successive reversals. All these counts are positive and even.

**All the counts in a walk are divisible by four, or all are two modulo four.** For example, counts two and four cannot occur in the same walk. This follows from [four](SigmaPulsePaper.lean#L1301), including for the last pair of internal reversals.

More generally let $d$ be a nonnegative integer. Consider only pairs followed by at least $d$ further reversals. Put $M=2^{d+1}$. Then all their counts have the [same divisibility by $2^r$](SigmaPulsePaper.lean#L1266) for every $r\le M$. In particular they have identical two-adic valuations unless they are all multiples of $2^M$.

* For two further reversals the exceptional counts are multiples of 256.
* For three they are multiples of 65,536.
* If $2^M>32\lfloor\log_2(N^3)\rfloor+89$, the [cubic bound](SigmaPulsePaper.lean#L1081) excludes the exception. Each such count [satisfies](SigmaPulsePaper.lean#L1094) $\nu_2(h)=\nu_2(u)-2$ with $u$ the quadratic coefficient at the first reversal.

The number of reversals is still unrestricted by this result. The statement concerns polynomial identities along an observed prime path. Obtaining such paths for a general orbit in [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination) is a separate difficulty.

## Proof

Choose a working modulus $2^{r}$ with $2^{r-1}\mid u/4$ in the rationals integral at two. The same divisibility holds at all internal reversals by [the valuation comparison](SigmaPulsePaper.lean#L1143).

For a quadratic base $Q$ with outgoing contact $w$ set $s=Q(w)$ and $b=Q'(w)$. Then $s$ is even, $b+1$ is a multiple of $s^2$, and $s-wb$ is a multiple of $s^3$ by [the contact equations](SigmaPulsePaper.lean#L263). If $s^2$ vanishes at the working modulus, $Q(X)$ reduces to $-X$. So does the preceding cubic. The [backward step](SigmaPulsePaper.lean#L442) propagates this through the ordinary passage and the [previous reversal](SigmaPulsePaper.lean#L516) has $s$ vanishing at that modulus. Thus the guaranteed number of bits [doubles per reversal](SigmaPulsePaper.lean#L899), up to the chosen cutoff.

In the intervening cubic $LX^3+BX^2+CX+H$ use the fixed scale $u$ of the left reversal. Write

$$G=B/(2u),\qquad \delta=(C-B^2/(4L))/u.$$

At the first cubic $G=-1$ and $\delta=u/4$ modulo the working modulus. [Each step](SigmaPulsePaper.lean#L709) preserves the first residue and adds $u/4-1$ to the second. At the final cubic $\delta+G=u/4$ at this precision, even when changing scales. There are $h-1$ steps and this number is odd. Subtraction [gives](SigmaPulsePaper.lean#L798) $h\equiv u/4\pmod{2^r}$. Use the full precision $r=\nu_2(u)-1$ if it is available, and otherwise use $r=M$.

## Verification

After the [gap check](BEND.md#verification), run

~~~sh
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/SigmaPulsePaper.olean" SigmaPulsePaper.lean
leanchecker --verbose SigmaPulsePaper
~~~

Lean 4.33.1 and 4.34.1 passed with identical source, SHA-256 `0ac42011d8a1751f5c5644ce50cff17f85c49fb00af6890bce991e2beb418db7`. All nine printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.
