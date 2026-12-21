# Two logarithms for the length of a quartic path

[**SigmaLoft.uniform**](SigmaLoftAll.lean#L1340) gives an absolute integer $J$ with the following property. Write $\ell(b)$ for the least nonnegative integer $j$ with $b\le 2^j$. Fix a nonzero integer $L$, a bound $B\ge |L|$, and a path of $K+1$ rows as in [the quartic slope theorem](KITTIWAKE.md). Then
$$
  K\le J+571200\,\ell(\ell(B)).
$$
The additive constant is large. The coefficient of the two logarithms is explicit.

Concretely, take primitive integral polynomials $Q_i,A_i$ of degrees one and two respectively. Put $X_i=A_i Q_i^2$ with common leading coefficient $L$. At every edge require the polynomial identity
$$
  X_{i+1}=(A_i+1)(Q_i^2+Q_i+1)-1 .
$$
At one common nonnegative integer argument the values $q_i,a_i$ are primes with $q_i=2\bmod 3$, $a_i=1\bmod 3$, $a_i\ge3$, and $|L|<\min(q_i^2,a_i^2)$. Require $q_i$ coprime to the slope $c_i$ of $Q_i$. See [Point and Path](SigmaPetrelPaper.lean#L311).

## A bound that can be applied repeatedly

Set $g_i=\gcd(|c_i|,|c_{i+1}|)$. The cost of a sequence of overlaps is the product, over consecutive overlaps, of the absolute numerator and denominator of $g_{i+1}/g_i$ in lowest terms. Let $W$ denote the cost of the first six overlaps. The whole cost divides $|L|$ by [the variation argument](SigmaPetrelPaper.lean#L547).

The [new estimate](SigmaLoftAll.lean#L832) bounds the cost of the entire suffix starting at overlap five by
$$
  C W^{28560},
$$
where $C$ is absolute. Three ingredients give the estimate.

1. **Two real constraints.** At the zero of $Q_{i+1}$, put $w=Q_i$, $U=w^2+w+1$. In a coordinate $t$ centered there, write $Q_i=w+ct$, $Q_{i+1}=dt$ and $A_i+1=bt^2+et+f$. The double root gives $fU=1$ and $eU=-fc(2w+1)$. After dividing by $t^2$, with $x=w+ct$, we get
   $$
     d^2 A_{i+1}=b(x^2+x+1)+ec(x+w+1)+fc^2 .
   $$
   At the zero of $Q_{i+2}$ we have $|A_{i+1}|\le1$. The [resulting bound](SigmaLoftAll.lean#L186) is $|L|\le (64c^2+2d^2)c^2$.
2. **A common scale on the suffix.** The [seven-row elimination](SigmaLoftAll.lean#L747) gives an index $i\in\{3,4\}$ and positive integers $A,E,D$ bounded by fixed powers of $W$ times constants. With $c=c_i,d=c_{i+1}$ and $w$ as above, we have $E(w^2+w+1)=A$, $c\mid dED$ and $c^2\ll W^{480}d^2$. At each prime $p$ put $v=v_p$, $b_p=v(AED)$ and $k=\max(0,v(d)-5b_p)$. Then $4v(d)\le v(L)+3b_p$. Both slopes have order at least $k$, and the linear and quadratic coefficients of $A_i$ about the sample have orders at least $k,2k$. The linear coefficient identity and the fact that the next sampled prime is a unit at $p$ [propagate this lower bound](SigmaLoftAll.lean#L444) until the first increase, after which the previous slope theorem applies. Also $4v(g_j)\le\max(4v(g_i),v(L))$ for every $j\ge i$.
3. **Subtract the scale before adding the changes.** At each prime the overlap orders never fall below a value reached by a strict increase. Subtracting $k$ gives [a bound on total variation](SigmaLoftAll.lean#L545). In particular, the cost from overlap $i$ onward times $d^4$ divides $L(AED)^{23}$. The real bound from step 1 removes $L/d^4$ and gives the claimed estimate.

## Length

If the current cost is at most $y^2$ with $y\ge C^2$, divide the first $571200$ changes into $114240$ disjoint groups of five. Some group has cost $W$ with $W^{114240}\le y^2$. The suffix estimate [reduces the cost to at most $y$](SigmaLoftAll.lean#L1193). Repeat.

At bounded cost the seven-row elimination gives a bounded list of normalized quadratic charts, one in each of a collection of disjoint intervals. Indeed $d\mid cE$ and $c^4\mid L(AE^2D)^4$ [bound the numerator and denominator](SigmaLoftAll.lean#L884) of the leading coefficient $L/c^4$. The norm $A/E$ and the sign of $2w+1$ determine $w$. At that point both the value and derivative are prescribed. [Strict increase of the vertex invariant](TURNING.md) rules out repetitions, giving [a uniform bound](SigmaLoftAll.lean#L1116) in this final case.

## Verification and scope

Run

~~~sh
python3 check-loft.py --lean /path/to/lean --mathlib /path/to/built/mathlib
~~~

The checker uses the existing source files and shearwater.json in this directory. It builds all 26 modules in a fresh directory and replays the kernel. On Lean 4.33.1 it uses a hash-checked compatibility edit in a temporary copy of SigmaIvy.light. The new proof is identical on both versions. See the [4.33.1](checks/loft-4.33.1.log) and [4.34.1](checks/loft-4.34.1.log) logs with 1164 matching axiom reports each.

This is a supplementary result for [Erdős 409, R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). It leaves open a length bound independent of $L$, and general prime chains need not be supplied with polynomial identities.
