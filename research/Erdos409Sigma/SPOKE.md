# A bound for the common divisor of two shifted primes

[The theorem in Lean](SigmaSpokeProof.lean#L107) gives an absolute constant $C>0$ for all orbits in [Erdős 409, step R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). Take $x_0>1$ and $x_{i+1}=\sigma(x_i)-1$. Suppose every divisor of $x_i$ coprime to its complement is congruent to $0,1,4$ or $9$ modulo $12$, at every index. Assume no term is squarefree.

Define the [repeated part](SigmaSpokeAll.lean#L275) of a term to be the product of all its prime powers of exponent at least two, each taken at its full exponent. Let $q,r$ be distinct primes. If the repeated part equals $c=q^2r^2$ for at least $2(\sigma(c)-c)$ consecutive terms, then

$$
\gcd(q+1,r+1)^{10} \le C(q+r+2)^9.
$$

The other prime factor need not exceed any prescribed threshold. For instance, if $q+1$ and $r+1$ are in a fixed ratio then both primes are bounded. This leaves open whether there are any such long runs, whether other types of repeated parts persist, and whether every orbit reaches a squarefree term.

## Proof

Write $\Delta=\sigma(c)-c$. [Each term in the run](SigmaSpokeAll.lean#L1537) is $cP$ for a prime $P$, and the primes increase strictly. For each prime $p$ dividing $\Delta$ the step acts by adding $c-1$ modulo $p$. Such a prime cannot divide $c$, since otherwise $x'=\sigma(c)(P+1)-1$ could not be divisible by $c$. A nonzero increment would meet zero twice in two complete periods. Both hits would have to be $cp$, which contradicts strict increase. Thus [every such prime](SigmaSpokeAll.lean#L1620) divides $c-1$.

Set $g=\gcd(q+1,r+1)$, $q+1=gx$, $r+1=gy$, $n=x+y$, $t=xy$. The two identities

$$
\Delta=gd,\qquad d=tn g^2-3tg+n,\qquad qr=tg^2-ng+1
$$

give a useful restriction on $d$. [Eliminating $g$](SigmaSpokeAll.lean#L1285) modulo any prime dividing $d$, using $(qr)^2=1$ there, shows that this prime divides

$$
n(n^2-2t)((n^2-4t)^2+2t^2) \le 3n^7.
$$

Put $z=2ng-3$. [Completing the square](SigmaSpokeAll.lean#L1423) gives $4nd=tz^2+(4n^2-9t)$ with strictly positive last summand. The primes in $tz^2$ divide $tz$. Those in $4nd$ divide four times the displayed product. Apply [the support bound from abc](SigmaSpokeProof.lean#L99) to this sum, after dividing out the common factor. It gives

$$
(tz^2)^{21} \le K(48tz n^9)^{22}.
$$

[Cancellation](SigmaSpokeAll.lean#L1502) using $ng\le z$ and $4t\le n^2$ gives $g\le K48^{22} n^9$. Multiplying by $g^9$ yields the claim.

## Verification

The [Mathlib-only file](SigmaSpokeAll.lean#L1667) proves the implication from the explicit [support inequality](SigmaSpokeAll.lean#L1477). Its 92 axiom reports can be reproduced with either pinned Mathlib build. See the [4.33.1 log](checks/spoke-4.33.1.log) and [4.34.1 log](checks/spoke-4.34.1.log).

```sh
python3 check-spoke.py --lean "$LEAN" --mathlib "$MATHLIB"
```

The [second file](SigmaSpokeProof.lean) supplies that inequality from [OpenAI Math at 0a7d702](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean). For the [full check](checks/spoke-proof.log), set LEAN to the actual Lean 4.34.1 executable, MATHLIB to a built checkout at d13f23b723b8a846827a245b89c10fc7d3f11612, and OAI_ROOT to the lean directory of the OpenAI Math checkout.

```sh
python3 check-spoke-proof.py --lean "$LEAN" --mathlib "$MATHLIB" --oai-root "$OAI_ROOT"
```

Both scripts accept an optional `--packages` directory. The full check identifies all 507 transitive OpenAI Math modules by a manifest digest, compiles them in a clean directory, runs kernel replay, then checks both application modules and compares the [first](checks/SigmaSpokeAll.axioms.txt) and [second](checks/SigmaSpokeProof.axioms.txt) axiom reports.
