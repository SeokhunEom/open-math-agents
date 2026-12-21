# Size and degree bounds for a run with two squared primes

For $q,r>1$ write
$$
 \Delta=(q+1)r^2+(q^2+q+1)(r+1).
$$
Suppose $\operatorname{rad}(\Delta)\mid q^2r^2-1$.

## Integer sizes

For each integer $k\ge1$ there is a positive constant $C_k$ such that
$$
 r^k\le C_k q^{10k+1},\qquad q^k\le C_k r^{10k+1}.
$$
The [uniform estimate](SigmaWhimbrelAll.lean#L139) applies even if $q,r$ are composite. The condition is symmetric because $\Delta=(q^2+q+1)(r^2+r+1)-q^2r^2$.

In a counterexample to [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2), put $c(x)=\gcd(x,(x/\operatorname{rad}x)^2)$. If $c(x)=q^2r^2$ for at least $2\Delta$ consecutive terms, with $q,r$ distinct primes, then [the support condition follows](SPOKE.md). Hence [**SigmaWhimbrel.direct**](SigmaWhimbrelAll.lean#L170) gives both inequalities with the same constant for every such run in every counterexample.

To see the exponent, put $U=q^2+q+1$, $Y=2(q+1)r+U$, $Z=U(U-4(q+1))$. Then
$$
 Y^2-Z=4(q+1)\Delta,\qquad 0<|Z|\le33q^4.
$$
Every prime $p\mid\Delta$ has $r=q^3$ and $q^8=1$ modulo $p$. If $q=1$ modulo $p$ then $p\mid8$. Thus every prime dividing $4(q+1)\Delta$ divides $2(q+1)(q^2+1)(q^4+1)\le16q^7$. Applying the [abc bound](SigmaSpokeProof.lean#L39) with parameter $22k+1$ gives
$$
 (qr)^{22k}\le Y^{22k}\le K (528q^{11})^{22k+2}.
$$
Cancel $q^{22k}$ and take the 22nd root.

## Strict degree bounds

Take fixed $P,R\in\mathbb Q[T]$. Suppose coprime pairs $q,r>1$ satisfying the support condition have arbitrarily large sum with $q=P(t)$ and $r=R(t)$ for rational $t$. Write $m=\deg P$, $n=\deg R$. In addition to the [previous necessary conditions](AVOCET.md), [**SigmaWhimbrel.forced**](SigmaWhimbrelParam.lean#L24) proves
$$
 m<10n,\qquad n<10m.
$$
The strict endpoint needs a separate argument. For $m<n$ substitute $P,R$ for $q,r$ in $Y,Z$ above. Every complex zero of $F=Y^2-Z$ is a zero of $H=(P+1)(P^2+1)(P^4+1)$ by the root condition from [Avocet](AVOCET.md). Thus $F\mid HF'$ and
$$
 F\mid H(2Y'Z-YZ').
$$
The last polynomial is nonzero since $2\deg Y>\deg Z$. Hence $2m+2n\le7m+(m+n)+4m-1$, giving $n<10m$. See [the degree argument](SigmaWhimbrelDegree.lean#L35) and [its application](SigmaWhimbrelDegree.lean#L148).

Let $A,B\in\mathbb Q[T]$ with $A\ne0$ and let $R$ be the polynomial quotient of $B$ by $A$. If $P,R$ fail any of the combined conditions there are $\varepsilon>0$ and $N$ such that $|B(t)/A(t)-r|\ge\varepsilon$ whenever $q+r\ge N$ and $q=P(t)$ for the specified coprime pairs. The [orbit version](SigmaWhimbrelParam.lean#L40) holds uniformly for all the long runs above. Other pairs and the general termination question remain open.

## Reproduction

Use the [pinned dependencies](README.md#reproduction) and the [OpenAI Math sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).

~~~sh
python3 check-whimbrel-core.py --lean /path/to/lean-4.33.1/bin/lean --mathlib /path/to/mathlib4
python3 check-whimbrel.py --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The [Mathlib-only core](checks/whimbrel-core-4.33.1.log) passed on Lean 4.33.1 with five modules and 221 axiom reports. The [full Lean 4.34.1 replay](checks/whimbrel.log) covers 916 OpenAI Math modules followed by 13 application modules with 434 application axiom reports. Both scripts build in fresh directories.
